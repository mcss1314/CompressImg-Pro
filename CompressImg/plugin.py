#!/usr/bin/env python
# -*- coding: utf-8 -*-

import os
import sys
import time
import queue
import threading
import traceback
import json
import re
import html
import posixpath
import tempfile
import uuid
import atexit
import inspect
import math
import struct
import mimetypes
from io import BytesIO
from pathlib import Path
from collections import deque
from urllib.parse import unquote, quote

_PLUGIN_DIR = Path(__file__).resolve().parent
_VENDOR_DIR = _PLUGIN_DIR / "vendor"
MAX_PIXELS = 100_000_000  # 100 Megapixels 上限阈值
MAX_WORKERS = 8  # 最大并发处理线程数上限，防止多核机器批量处理大图时内存溢出
MAX_INFLIGHT_MEM_BYTES = 256 * 1024 * 1024  # 在途并发任务估算解码内存预算（256 MB）
MAX_RESULTS_PER_TICK = 10  # GUI 主线程单次 check_queue 最多消费结果数，防止大图批处理阻塞界面
CHECK_QUEUE_TIME_BUDGET_S = 0.025  # GUI 主线程单次 check_queue 时间预算（25 ms）
INIT_LOAD_TIME_BUDGET_S = 0.014  # 启动异步加载单帧时间预算（14 ms，兼顾小图秒开与大图不掉帧）
FILL_EXECUTOR_TIME_BUDGET_S = 0.015  # 主线程派发读图单帧时间预算（15 ms，确保中断按钮即时响应）
_EXIF_ORIENT_FORMATS = frozenset(('JPEG', 'JPG', 'TIFF', 'TIF', 'WEBP', 'PNG'))
SMALL_FILE_THRESHOLD_BYTES = 50 * 1024  # 小文件过滤阈值（50 KB）
_DLL_DIR_HANDLES = []  # 保留 Windows os.add_dll_directory 返回的句柄，防止被 GC 回收导致 DLL 搜索路径失效


def _get_plugin_version(default="1.1.9"):
    """从同目录 plugin.xml 动态读取插件版本号，避免代码与配置版本号脱节"""
    xml_path = _PLUGIN_DIR / "plugin.xml"
    try:
        if xml_path.exists():
            content = xml_path.read_text(encoding='utf-8', errors='ignore')
            m = re.search(r'<version>\s*([^<]+?)\s*</version>', content, re.IGNORECASE)
            if m and m.group(1).strip():
                return m.group(1).strip()
    except Exception:
        pass
    return default


def _sanitize_rename_prefix(raw_prefix):
    """规范化批量重命名前缀（仅保留安全 ASCII 字符，默认 'p'）"""
    if not raw_prefix:
        return 'p'
    cleaned = re.sub(r'[^A-Za-z0-9_-]', '', str(raw_prefix).strip())[:24]
    return cleaned or 'p'


def setup_environment():
    """初始化运行环境与 vendor 依赖包路径"""
    if not _VENDOR_DIR.exists():
        try:
            _VENDOR_DIR.mkdir(parents=True, exist_ok=True)
        except OSError:
            pass

    vendor_path = str(_VENDOR_DIR)
    if vendor_path not in sys.path:
        sys.path.insert(0, vendor_path)

    if sys.platform == 'win32' and hasattr(os, 'add_dll_directory'):
        try:
            _DLL_DIR_HANDLES.append(os.add_dll_directory(vendor_path))
        except Exception:
            pass
        try:
            vendor_items = list(_VENDOR_DIR.iterdir())
        except Exception:
            vendor_items = []
        for item in vendor_items:
            if item.is_dir() and (item.name.endswith('.libs') or item.name == 'imagequant'):
                try:
                    _DLL_DIR_HANDLES.append(os.add_dll_directory(str(item)))
                except Exception:
                    pass


setup_environment()

import tkinter as tk
from tkinter import ttk, messagebox

# 正则匹配表达式（结合词法级属性扫描与 CSS 词法扫描，避免误匹配属性值内部文本、注释或字符串）
# 未加引号的属性区排除 '<'，避免未闭合标签或正文中的 '<a <b' 触发平方级回溯卡死
_TAG_ATTR_BODY = r'(?:[^<>"\']|"[^"]*"|\'[^\']*\')*'
_RE_META_TAG = re.compile(rf'<(?:[a-zA-Z0-9_-]+:)?meta(?=[\s/>]){_TAG_ATTR_BODY}>', re.IGNORECASE | re.DOTALL)
_RE_TAG_OPEN = re.compile(r'^<[a-zA-Z0-9_:-]+')
_RE_TAG_ATTR_NEXT = re.compile(
    r'(\s*)([a-zA-Z_:][a-zA-Z0-9_.:-]*)(?:(\s*=\s*)(?:(["\'])(.*?)\4|((?:[^\s"\'=<>`/]|/(?!>))+)))?',
    re.DOTALL
)
_RE_TAG_CLOSE = re.compile(r'^\s*/?>$')
# 用于重命名顺序统计的媒体标签（兼容 svg:image / xhtml:img 等 XML 命名空间前缀）
_RE_MEDIA_TAG = re.compile(rf'<(?:[a-zA-Z0-9_-]+:)?(?:img|image|feimage|source|video|object|embed|input)(?=[\s/>]){_TAG_ATTR_BODY}>', re.IGNORECASE | re.DOTALL)
_RE_MEDIA_TAG_NAME = re.compile(r'^<(?:[a-zA-Z0-9_-]+:)?(?:img|image|feimage|source|video|object|embed|input)(?=[\s/>])', re.IGNORECASE)
# 用于引用重写的所有可能指向图片资源的标签（含 <a href="..."> 图片超链接、<video poster="...">、<object data="...">、<link href="..."> 及命名空间前缀）
_RE_REF_TAG = re.compile(rf'<(?:[a-zA-Z0-9_-]+:)?(?:img|image|feimage|source|a|video|object|link|embed|input)(?=[\s/>]){_TAG_ATTR_BODY}>', re.IGNORECASE | re.DOTALL)
_RE_REF_TAG_NAME = re.compile(r'^<(?:[a-zA-Z0-9_-]+:)?(?:img|image|feimage|source|a|video|object|link|embed|input)(?=[\s/>])', re.IGNORECASE)
_RE_IMG_REF_ATTR_NAME = re.compile(r'^(?:src|(?:[a-zA-Z0-9_-]+:)?href|poster|data)$', re.IGNORECASE)
# 可包含 CSS url(...) 引用的 SVG 表现属性（结合 CSS 词法扫描器提取/重写，避免误改普通文字属性）
_SVG_URL_ATTR_NAMES = frozenset((
    'fill', 'stroke', 'filter', 'mask', 'clip-path',
    'marker-start', 'marker-mid', 'marker-end', 'marker',
    'cursor', 'shape-outside',
))
_RE_TAG_NAME_PREFIX = re.compile(r'([a-zA-Z][a-zA-Z0-9_:-]*)(?=[\s/>])')
_RE_STYLE_OR_SCRIPT_TAG = re.compile(r'^(?:[a-zA-Z0-9_-]+:)?(style|script)$', re.IGNORECASE)
_END_TAG_RE_CACHE = {}
_RE_HTML_COMMENT = re.compile(r'<!--.*?-->', re.DOTALL)
_RE_XML_ENC_BYTES = re.compile(rb'^\s*<\?xml[^>]*encoding=["\']([^"\']+)["\']', re.IGNORECASE)
_RE_XML_ENC_STR = re.compile(r'(^\ufeff?\s*<\?xml[^>]*?\bencoding=["\'])([^"\']+)(["\'])', re.IGNORECASE)
_RE_CSS_CHARSET_BYTES = re.compile(rb'^\s*@charset\s+["\']([^"\']+)["\']\s*;', re.IGNORECASE)
_RE_CSS_CHARSET_STR = re.compile(r'(^\ufeff?\s*@charset\s+["\'])([^"\']+)(["\']\s*;)', re.IGNORECASE)
_RE_BARE_AMP = re.compile(r'&(?!#(?:\d+|x[0-9a-fA-F]+);|[A-Za-z][A-Za-z0-9]+;)')
_RE_CSS_ESCAPE = re.compile(
    r'\\(?:(?P<newline>\r\n|[\n\r\f])|(?P<hex>[0-9a-fA-F]{1,6})(?:\r\n|[ \t\r\n\f])?|(?P<char>[^\r\n\f0-9a-fA-F]))'
)

IMAGE_EXTENSIONS = frozenset(('.png', '.jpg', '.jpeg', '.webp', '.gif', '.bmp', '.svg', '.tif', '.tiff', '.ico'))

# 属于图像结构/显示控制而非隐私元数据的 Pillow info 键集合
_STRUCTURAL_INFO_KEYS = frozenset((
    'transparency', 'duration', 'loop', 'background', 'version', 'extension',
    'jfif', 'jfif_version', 'jfif_unit', 'jfif_density', 'dpi', 'resolution', 'aspect',
    'progressive', 'progression', 'interlace', 'compression', 'bitdepth', 'planes',
    'gamma', 'srgb', 'chromaticity', 'adobe', 'adobe_transform', 'sizes',
))

# TIFF 6.0 结构性 IFD 标签（非隐私元数据；274 Orientation 与 34675 ICC 由专门管线处理）
_TIFF_STRUCTURAL_TAGS = frozenset((
    254, 255, 256, 257, 258, 259, 262, 266, 273, 274, 277, 278, 279,
    280, 281, 282, 283, 284, 296, 317, 320, 322, 323, 324, 325,
    338, 339, 530, 531, 532, 34675,
))
# 指向子 IFD 偏移的 TIFF 指针标签，复制至新 IFD 时跳过原始偏移量以防损坏指针
_TIFF_SUBIFD_POINTER_TAGS = frozenset((34665, 34853, 40965))

# WebP 无损压缩 0~9 级映射表，直接对齐 libwebp 官方 WebPConfigLosslessPreset (cwebp -z 0..9)，
# 保证各级别压缩率与耗时双单调递增，避免旧版 round(lvl*6/9) 产生重复档位及 method 耗时倒挂
_WEBP_LOSSLESS_PRESETS = (
    (0, 0),
    (1, 20),
    (2, 25),
    (3, 30),
    (3, 50),
    (4, 50),
    (4, 75),
    (4, 90),
    (5, 90),
    (6, 100),
)

# 明确区分 16 位整数灰度、32 位整数灰度 (I) 与 32 位浮点灰度 (F)
_GRAY_16BIT_MODES = frozenset(('I;16', 'I;16B', 'I;16L', 'I;16N'))
_GRAY_32BIT_MODES = frozenset(('I', 'F'))
_HIGH_BIT_GRAY_MODES = _GRAY_16BIT_MODES | _GRAY_32BIT_MODES
_TIFF_NATIVE_MODES = frozenset(('1', 'L', 'LA', 'P', 'RGB', 'RGBA', 'I', 'F')) | _GRAY_16BIT_MODES
_TIFF_LOSSY_COMPRESSIONS = frozenset(('jpeg', 'tiff_jpeg', 'ojpeg', 'webp', 'tiff_webp', 'jp2000', 'jpeg2000'))

# Pillow 实际输出格式 -> 标准 MIME 映射
_FORMAT_TO_MIME = {
    'JPEG': 'image/jpeg',
    'JPG': 'image/jpeg',
    'PNG': 'image/png',
    'WEBP': 'image/webp',
    'GIF': 'image/gif',
    'BMP': 'image/bmp',
    'TIFF': 'image/tiff',
    'ICO': 'image/x-icon',
    'AVIF': 'image/avif',
    'JXL': 'image/jxl',
    'HEIF': 'image/heif',
    'JPEG2000': 'image/jp2',
}

_MIME_MAP = {
    'jpg': 'image/jpeg',
    'jpeg': 'image/jpeg',
    'jfif': 'image/jpeg',
    'png': 'image/png',
    'apng': 'image/apng',
    'webp': 'image/webp',
    'gif': 'image/gif',
    'svg': 'image/svg+xml',
    'bmp': 'image/bmp',
    'tif': 'image/tiff',
    'tiff': 'image/tiff',
    'ico': 'image/x-icon',
    'cur': 'image/x-icon',
    'avif': 'image/avif',
    'jxl': 'image/jxl',
    'heic': 'image/heic',
    'heif': 'image/heif',
    'jp2': 'image/jp2',
    'j2k': 'image/jp2',
    'jpx': 'image/jpx',
    'tga': 'image/x-tga',
    'ppm': 'image/x-portable-pixmap',
    'pgm': 'image/x-portable-graymap',
    'pbm': 'image/x-portable-bitmap',
    'pnm': 'image/x-portable-anymap',
    'xbm': 'image/x-xbitmap',
    'pcx': 'image/x-pcx',
}


class _DummyUnidentifiedImageError(Exception):
    pass


def _import_pillow_with_fallback():
    """优先加载运行环境/vendor 中的 Pillow；若 vendor 二进制 ABI 不兼容则自动剥离 vendor 回退系统/Sigil 内置 Pillow"""
    try:
        import PIL as _pil
        from PIL import Image as _Image, ImageTk as _ImageTk, UnidentifiedImageError as _UIE
        from PIL import ImageOps as _ImageOps, ImageChops as _ImageChops, PngImagePlugin as _PngImagePlugin, ImageFile as _ImageFile
        _Image.MAX_IMAGE_PIXELS = MAX_PIXELS
        _ImageFile.MAXBLOCK = max(getattr(_ImageFile, 'MAXBLOCK', 65536), 4 * 1024 * 1024)
        return _pil, _Image, _ImageTk, _UIE, _ImageOps, _ImageChops, _PngImagePlugin
    except ImportError:
        vendor_path = str(_VENDOR_DIR)
        if vendor_path in sys.path:
            removed_indices = [i for i, p in enumerate(sys.path) if p == vendor_path]
            for i in reversed(removed_indices):
                sys.path.pop(i)
            for mod_name in [k for k in list(sys.modules) if k == 'PIL' or k.startswith('PIL.')]:
                sys.modules.pop(mod_name, None)
            try:
                import PIL as _pil
                from PIL import Image as _Image, ImageTk as _ImageTk, UnidentifiedImageError as _UIE
                from PIL import ImageOps as _ImageOps, ImageChops as _ImageChops, PngImagePlugin as _PngImagePlugin, ImageFile as _ImageFile
                _Image.MAX_IMAGE_PIXELS = MAX_PIXELS
                _ImageFile.MAXBLOCK = max(getattr(_ImageFile, 'MAXBLOCK', 65536), 4 * 1024 * 1024)
                return _pil, _Image, _ImageTk, _UIE, _ImageOps, _ImageChops, _PngImagePlugin
            except ImportError:
                sys.path.insert(0, vendor_path)
        return None, None, None, _DummyUnidentifiedImageError, None, None, None


PIL, Image, ImageTk, UnidentifiedImageError, ImageOps, ImageChops, PngImagePlugin = _import_pillow_with_fallback()

try:
    from PIL import TiffImagePlugin
except Exception:
    TiffImagePlugin = None

try:
    from PIL import ImageCms
except Exception:
    ImageCms = None

_TLS = threading.local()


def _get_srgb_profile():
    """为当前线程懒加载独立的 sRGB Profile，避免多线程共享 LittleCMS 句柄引发崩溃"""
    if ImageCms is None:
        return None
    profile = getattr(_TLS, 'srgb_profile', None)
    if profile is None:
        try:
            profile = ImageCms.createProfile('sRGB')
            _TLS.srgb_profile = profile
        except Exception:
            return None
    return profile


def _get_lab_profile():
    """为当前线程懒加载独立的 CIELAB Profile，用于安全转换 LAB 色彩空间图像"""
    if ImageCms is None:
        return None
    profile = getattr(_TLS, 'lab_profile', None)
    if profile is None:
        try:
            profile = ImageCms.createProfile('LAB')
            _TLS.lab_profile = profile
        except Exception:
            return None
    return profile


def _get_icc_color_space(icc_bytes):
    """解析 ICC Profile 的色彩空间标识（如 'RGB' / 'GRAY' / 'CMYK' / 'LAB'），无法解析时返回空串"""
    if not icc_bytes or ImageCms is None:
        return ''
    try:
        prof = ImageCms.ImageCmsProfile(BytesIO(icc_bytes))
        return (getattr(prof.profile, 'xcolor_space', '') or '').strip().upper()
    except Exception:
        return ''


def convert_lab_to_rgb(img):
    """将 CIELAB 色彩空间图像安全转换为 sRGB RGB（Pillow 原生 convert('RGB') 不支持 LAB）"""
    if img is None or img.mode != 'LAB':
        return img
    srgb_profile = _get_srgb_profile()
    lab_profile = _get_lab_profile()
    if ImageCms is not None and srgb_profile is not None and lab_profile is not None:
        try:
            return ImageCms.profileToProfile(img, lab_profile, srgb_profile, outputMode='RGB')
        except Exception:
            pass
    return img

HAS_IMAGEQUANT = False
imagequant = None
try:
    import imagequant as _iq
    if hasattr(_iq, 'quantize_pil_image'):
        imagequant = _iq
        HAS_IMAGEQUANT = True
except Exception:
    pass


def get_image_mime(filename_or_ext, default=None):
    """根据文件扩展名推断 EPUB / W3C 标准 MIME 类型（未知扩展名不强行默认 image/jpeg）"""
    if not filename_or_ext:
        return default
    ext = posixpath.splitext(filename_or_ext)[1].lower().lstrip('.')
    if ext in _MIME_MAP:
        return _MIME_MAP[ext]
    if ext:
        guessed, _ = mimetypes.guess_type(f"file.{ext}")
        if guessed and guessed.startswith('image/'):
            return guessed
    return default


def iter_tag_attributes(tag_text):
    """按 HTML/XML 词法顺序扫描标签真实属性，返回 (attr_name, val, quote_ch, val_start, val_end) 并跳过属性值内部文本"""
    m_open = _RE_TAG_OPEN.match(tag_text)
    if not m_open:
        return
    pos = m_open.end()
    n = len(tag_text)
    while pos < n:
        if _RE_TAG_CLOSE.match(tag_text[pos:]):
            break
        m = _RE_TAG_ATTR_NEXT.match(tag_text, pos)
        if not m or m.end() == pos:
            pos += 1
            continue
        attr_name = m.group(2)
        eq = m.group(3)
        quote_ch = m.group(4)
        if eq is not None:
            if quote_ch is not None:
                val = m.group(5) if m.group(5) is not None else ""
                val_start, val_end = m.span(5)
            else:
                val = m.group(6) if m.group(6) is not None else ""
                val_start, val_end = m.span(6)
            yield attr_name, val, quote_ch, val_start, val_end
        pos = m.end()


def _get_end_tag_regex(tag_name_lower):
    pat = _END_TAG_RE_CACHE.get(tag_name_lower)
    if pat is None:
        pat = re.compile(rf'</{re.escape(tag_name_lower)}\s*>', re.IGNORECASE)
        _END_TAG_RE_CACHE[tag_name_lower] = pat
    return pat


def iter_html_tokens(text):
    """
    线性时间 O(N) HTML/XHTML/SVG 顶层词法扫描器：
    精确区分 comment / cdata / style / script / tag，避免未闭合标签、数学 '<a <b' 或缺失 </style> 时触发正则回溯卡死。
    产出 (kind, start, end, extra)：
      - kind == 'style': extra 为 (body_start, body_end)
      - 其他 kind ('comment' / 'cdata' / 'script' / 'tag'): extra 为 None
    """
    if not text:
        return
    n = len(text)
    pos = 0
    no_comment_end = False
    no_cdata_end = False
    no_quote_from = {}
    no_end_tags = set()

    while pos < n:
        lt = text.find('<', pos)
        if lt == -1:
            break

        # 1. HTML/XML 注释 <!-- ... -->
        if text.startswith('<!--', lt):
            if not no_comment_end:
                end = text.find('-->', lt + 4)
                if end != -1:
                    yield ('comment', lt, end + 3, None)
                    pos = end + 3
                    continue
                no_comment_end = True
            pos = lt + 4
            continue

        # 2. CDATA 区块 <![CDATA[ ... ]]>
        if text.startswith('<![CDATA[', lt):
            if not no_cdata_end:
                end = text.find(']]>', lt + 9)
                if end != -1:
                    yield ('cdata', lt, end + 3, None)
                    pos = end + 3
                    continue
                no_cdata_end = True
            pos = lt + 9
            continue

        # 3. 开始标签 <tagname ...>
        m_name = _RE_TAG_NAME_PREFIX.match(text, lt + 1)
        if not m_name:
            pos = lt + 1
            continue

        tag_name = m_name.group(1)
        k = m_name.end()
        gt = -1
        hit_unclosed_lt = -1
        aborted_quote = False
        expect_attr_val = False

        while k < n:
            ch = text[k]
            if ch == '>':
                gt = k
                break
            if ch == '<':
                hit_unclosed_lt = k
                break
            if ch == '=':
                expect_attr_val = True
                k += 1
                continue
            if ch in (' ', '\t', '\n', '\r', '\f'):
                k += 1
                continue
            if ch == '"' or ch == "'":
                if expect_attr_val:
                    if k >= no_quote_from.get(ch, n):
                        aborted_quote = True
                        break
                    q_end = text.find(ch, k + 1)
                    if q_end == -1:
                        if k < no_quote_from.get(ch, n):
                            no_quote_from[ch] = k
                        aborted_quote = True
                        break
                    k = q_end + 1
                    expect_attr_val = False
                    continue
                k += 1
                continue
            expect_attr_val = False
            k += 1

        if gt == -1:
            pos = hit_unclosed_lt if hit_unclosed_lt != -1 else (lt + 1 if aborted_quote else n)
            continue

        tag_end = gt + 1
        is_self_closing = (gt > lt and text[gt - 1] == '/')

        # 4. 非自闭合的 style / script 区块
        m_ss = _RE_STYLE_OR_SCRIPT_TAG.match(tag_name) if not is_self_closing else None
        if m_ss is not None:
            tag_low = tag_name.lower()
            block_kind = m_ss.group(1).lower()
            if tag_low not in no_end_tags:
                m_close = _get_end_tag_regex(tag_low).search(text, tag_end)
                if m_close is not None:
                    if block_kind == 'style':
                        yield ('style', lt, m_close.end(), (tag_end, m_close.start()))
                    else:
                        yield ('script', lt, m_close.end(), None)
                    pos = m_close.end()
                    continue
                no_end_tags.add(tag_low)

        yield ('tag', lt, tag_end, None)
        pos = tag_end


def rewrite_html_tokens(text, token_rewriter):
    """基于 O(N) 词法扫描器按精确切片重写 HTML/SVG 中的 style 块与标签，未修改时原样返回"""
    edits = []
    for kind, start, end, extra in iter_html_tokens(text):
        if kind not in ('style', 'tag'):
            continue
        repl = token_rewriter(kind, start, end, extra)
        if repl is not None:
            edits.append((start, end, repl))
    if not edits:
        return text
    out = []
    last = 0
    for start, end, repl in edits:
        out.append(text[last:start])
        out.append(repl)
        last = end
    out.append(text[last:])
    return "".join(out)


def rewrite_tag_attributes(tag_text, transform_fn):
    """基于精确位置切片重写标签真实属性值，完整保留原有引号、空格、布尔属性与属性顺序"""
    edits = []
    for attr_name, orig_val, quote_ch, val_start, val_end in iter_tag_attributes(tag_text):
        new_val = transform_fn(attr_name, orig_val, quote_ch)
        if new_val != orig_val and val_start >= 0 and val_end >= val_start:
            edits.append((val_start, val_end, new_val))
    if not edits:
        return tag_text
    out = []
    last = 0
    for start, end, repl in edits:
        out.append(tag_text[last:start])
        out.append(repl)
        last = end
    out.append(tag_text[last:])
    return "".join(out)


_CSS_WHITESPACE = frozenset((' ', '\t', '\n', '\r', '\f'))
_HEX_DIGITS = frozenset('0123456789abcdefABCDEF')


def _is_css_ident_char(ch):
    return ch.isalnum() or ch in ('_', '-') or ord(ch) > 127


def _is_css_non_printable(ch):
    """按 CSS Syntax Level 3 §4.2 判断非打印码点：U+0000..U+0008、U+000B、U+000E..U+001F、U+007F"""
    cp = ord(ch)
    return (0x00 <= cp <= 0x08) or cp == 0x0B or (0x0E <= cp <= 0x1F) or cp == 0x7F


def _consume_bad_url_remnants(css_text, pos):
    """按 CSS Syntax Level 3 §4.3.14 消费 bad-url 剩余字符，直至未转义的 ')' 或 EOF"""
    n = len(css_text)
    k = pos
    while k < n:
        c = css_text[k]
        if c == ')':
            return k + 1
        if c == '\\' and k + 1 < n and css_text[k + 1] not in ('\n', '\r', '\f'):
            k += 2
            continue
        k += 1
    return n


_RE_XML_QUOTE_ENTITY = re.compile(r'&(?:quot|apos|#34|#x22|#39|#x27);', re.IGNORECASE)


def _match_quote_token(text, pos, allow_xml_entities=False):
    """匹配 CSS 引号起止标记（原生 " / ' 或 XHTML/XML 中的 &quot; / &apos; / 数字实体），返回 (token_str, kind)"""
    if pos >= len(text):
        return None, None
    ch = text[pos]
    if ch == '"':
        return '"', 'd'
    if ch == "'":
        return "'", 's'
    if allow_xml_entities and ch == '&':
        m = _RE_XML_QUOTE_ENTITY.match(text, pos)
        if m:
            tok = m.group(0)
            low = tok.lower()
            kind = 'd' if low in ('&quot;', '&#34;', '&#x22;') else 's'
            return tok, kind
    return None, None


def _scan_css_urls(css_text, allow_xml_entities=False):
    """
    CSS 词法状态机扫描器：
    - 优先识别并完整跳过 /* ... */ 注释；
    - 先检测标识符边界上的 url(...) 函数再处理普通字符串字面量，防止误跳过 url("...") 的带引号参数；
    - 支持 XHTML/XML 属性中的实体编码引号（&quot; / &apos; / &#34; / &#39;）并精确保留原始实体文本；
    - 正确处理转义引号、未加引号 URL 中的反斜杠转义及大小写变体。
    返回 [(val_start, val_end, raw_url, quote_tok), ...]
    """
    matches = []
    if not css_text:
        return matches

    n = len(css_text)
    i = 0
    while i < n:
        ch = css_text[i]

        # 1. CSS 注释 /* ... */
        if ch == '/' and i + 1 < n and css_text[i + 1] == '*':
            end = css_text.find('*/', i + 2)
            i = n if end == -1 else end + 2
            continue

        # 2. 先检测 url(...) 函数（不区分大小写，且前一个字符不能是 CSS 标识符字符）
        if ch in ('u', 'U') and i + 3 <= n and css_text[i:i + 3].lower() == 'url':
            prev_ok = (i == 0) or (not _is_css_ident_char(css_text[i - 1]))
            if prev_ok:
                j = i + 3
                if j < n and css_text[j] == '(':
                    j += 1
                    while j < n and css_text[j] in _CSS_WHITESPACE:
                        j += 1
                    q_tok, q_kind = _match_quote_token(css_text, j, allow_xml_entities=allow_xml_entities)
                    if q_tok is not None:
                        # 带引号 URL 参数（原生引号或 XML 实体引号）：允许内部括号与反斜杠转义，禁止未转义换行 (bad-string)
                        val_start = j + len(q_tok)
                        k = val_start
                        end_tok = None
                        while k < n:
                            c = css_text[k]
                            if c == '\\' and k + 1 < n:
                                if css_text[k + 1] == '\r' and k + 2 < n and css_text[k + 2] == '\n':
                                    k += 3
                                else:
                                    k += 2
                                continue
                            if c in ('\n', '\r', '\f'):
                                break
                            cand_tok, cand_kind = _match_quote_token(css_text, k, allow_xml_entities=allow_xml_entities)
                            if cand_tok is not None and cand_kind == q_kind:
                                end_tok = cand_tok
                                break
                            k += 1
                        if end_tok is not None:
                            val_end = k
                            m_close = k + len(end_tok)
                            while m_close < n and css_text[m_close] in _CSS_WHITESPACE:
                                m_close += 1
                            if m_close < n and css_text[m_close] == ')':
                                matches.append((val_start, val_end, css_text[val_start:val_end], q_tok))
                                i = m_close + 1
                                continue
                            i = m_close
                            continue
                        # bad-string（未转义换行或 EOF）：按 CSS Syntax Level 3 停在换行处/EOF，跳过已扫部分防误提取内部伪 URL
                        i = k
                        continue
                    else:
                        # 不带引号 URL 参数：严格按 CSS Syntax Level 3 区分开头/末尾/内部 CSS whitespace 与转义空白
                        val_start = j
                        k = j
                        val_end = None
                        invalid = False
                        while k < n:
                            c = css_text[k]
                            if c == '\\':
                                # 反斜杠后跟换行符 (LF/CR/FF) 或 EOF 属于非法转义 (bad-url)
                                if k + 1 >= n or css_text[k + 1] in ('\n', '\r', '\f'):
                                    invalid = True
                                    break
                                if css_text[k + 1] in _HEX_DIGITS:
                                    k += 1
                                    hex_count = 0
                                    while k < n and hex_count < 6 and css_text[k] in _HEX_DIGITS:
                                        k += 1
                                        hex_count += 1
                                    # 十六进制转义后的至多 1 个 CSS 空白（CRLF 视为 1 个）属于转义终止符
                                    if k + 1 < n and css_text[k] == '\r' and css_text[k + 1] == '\n':
                                        k += 2
                                    elif k < n and css_text[k] in _CSS_WHITESPACE:
                                        k += 1
                                else:
                                    k += 2
                                continue
                            if c == ')':
                                val_end = k
                                break
                            if c in _CSS_WHITESPACE:
                                # 仅允许末尾 CSS whitespace 紧接 ')'；若后续仍有内容则属于内部未转义空白 (bad-url)
                                val_end = k
                                while k < n and css_text[k] in _CSS_WHITESPACE:
                                    k += 1
                                if k >= n or css_text[k] != ')':
                                    invalid = True
                                break
                            if c in ('"', "'", '(') or _is_css_non_printable(c):
                                invalid = True
                                break
                            k += 1
                        if not invalid and val_end is not None and k < n and css_text[k] == ')':
                            if val_end > val_start:
                                matches.append((val_start, val_end, css_text[val_start:val_end], None))
                            i = k + 1
                            continue
                        # bad-url（或未闭合的 url(...)）：消费剩余内容直至未转义的 ')' 或 EOF，防止误提取内部伪 URL
                        i = _consume_bad_url_remnants(css_text, k)
                        continue

        # 3. 位于 url(...) 之外的普通 CSS 字符串字面量（含 XML 实体引号字符串，跳过内部伪 url(...)）
        str_tok, str_kind = _match_quote_token(css_text, i, allow_xml_entities=allow_xml_entities)
        if str_tok is not None:
            i += len(str_tok)
            while i < n:
                c = css_text[i]
                if c == '\\' and i + 1 < n:
                    if css_text[i + 1] == '\r' and i + 2 < n and css_text[i + 2] == '\n':
                        i += 3
                    else:
                        i += 2
                    continue
                if c in ('\n', '\r', '\f'):
                    break
                cand_tok, cand_kind = _match_quote_token(css_text, i, allow_xml_entities=allow_xml_entities)
                if cand_tok is not None and cand_kind == str_kind:
                    i += len(cand_tok)
                    break
                i += 1
            continue

        i += 1

    return matches


def extract_css_urls(css_text, allow_xml_entities=False):
    """通过 CSS 词法状态机提取真实 url(...) 中的地址，自动跳过注释与普通字符串"""
    return [raw_url for _, _, raw_url, _ in _scan_css_urls(css_text, allow_xml_entities=allow_xml_entities) if raw_url]


def rewrite_css_urls(css_text, url_resolver, allow_xml_entities=False):
    """通过 CSS 词法状态机重写真实 url(...) 中的地址，完整保留注释、普通字符串与原有引号/实体格式"""
    scanned = _scan_css_urls(css_text, allow_xml_entities=allow_xml_entities)
    if not scanned:
        return css_text
    edits = []
    for val_start, val_end, raw_url, _quote_tok in scanned:
        new_url = url_resolver(raw_url)
        if new_url != raw_url:
            if allow_xml_entities and '&' in new_url:
                new_url = _RE_BARE_AMP.sub('&amp;', new_url)
            edits.append((val_start, val_end, new_url))
    if not edits:
        return css_text
    out = []
    last = 0
    for start, end, repl in edits:
        out.append(css_text[last:start])
        out.append(repl)
        last = end
    out.append(css_text[last:])
    return "".join(out)


def normalize_image_mime(mime_str):
    """归一化图片 MIME（兼容非标准 image/jpg 等写法）"""
    m = (mime_str or '').strip().lower()
    if m == 'image/jpg':
        return 'image/jpeg'
    return m


def split_url_suffix(url_str):
    """拆分 URL 路径与 Query / Hash 后缀"""
    q_idx = url_str.find('?')
    h_idx = url_str.find('#')

    if q_idx != -1 and h_idx != -1:
        split_idx = min(q_idx, h_idx)
    elif q_idx != -1:
        split_idx = q_idx
    elif h_idx != -1:
        split_idx = h_idx
    else:
        return url_str, ""

    return url_str[:split_idx], url_str[split_idx:]


def _split_comma_joined_srcset_urls(token):
    """
    仅当所有逗号分段均形似独立图片 URL（具备已知图片扩展名或明确路径前缀）时才按逗号拆分；
    否则遵循 HTML5 srcset 规范将含内部逗号的文件名（如 images/a,b.png）保持为单一 URL。
    """
    if ',' not in token or token.lower().startswith('data:'):
        return [token]
    parts = [p.strip() for p in token.split(',')]
    if len(parts) < 2 or any(not p for p in parts):
        return [token]

    def _looks_like_standalone_url(seg):
        clean_seg, _ = split_url_suffix(seg)
        ext = posixpath.splitext(clean_seg.lower())[1]
        return ext in IMAGE_EXTENSIONS

    if all(_looks_like_standalone_url(p) for p in parts):
        return parts
    return [token]


def parse_srcset_candidates(srcset_val):
    """按 HTML5 srcset 语法解析候选项列表，返回 [(url, descriptor), ...]（兼顾含逗号文件名与无空格逗号分隔）"""
    candidates = []
    if not srcset_val:
        return candidates

    n = len(srcset_val)
    i = 0
    while i < n:
        while i < n and (srcset_val[i].isspace() or srcset_val[i] == ','):
            i += 1
        if i >= n:
            break

        url_start = i
        while i < n and not srcset_val[i].isspace():
            i += 1
        url_token = srcset_val[url_start:i]

        if url_token.endswith(','):
            clean_url = url_token.rstrip(',')
            if clean_url:
                for part in _split_comma_joined_srcset_urls(clean_url):
                    candidates.append((part, ""))
            continue

        while i < n and srcset_val[i].isspace():
            i += 1

        desc_start = i
        in_parens = 0
        while i < n:
            ch = srcset_val[i]
            if ch == '(':
                in_parens += 1
            elif ch == ')' and in_parens > 0:
                in_parens -= 1
            elif ch == ',' and in_parens == 0:
                break
            i += 1

        descriptor = srcset_val[desc_start:i].strip()
        if i < n and srcset_val[i] == ',':
            i += 1

        if descriptor:
            candidates.append((url_token, descriptor))
        else:
            for part in _split_comma_joined_srcset_urls(url_token):
                candidates.append((part, ""))

    return candidates


def normalize_bookpath(path):
    """规范化已解码的 EPUB 内部路径（bookpath 或已解码 href）：仅统一分隔符并清理首部斜杠与冗余相对段，幂等且不做 HTML/URL 反转义"""
    if not path:
        return ""
    cleaned = path.replace('\\', '/').strip()
    if not cleaned:
        return ""
    norm = posixpath.normpath(cleaned).lstrip('/')
    return "" if norm == '.' else norm


def normalize_manifest_href(href):
    """规范化 Sigil Manifest API 返回的相对 href（Sigil Opf_Parser 已执行 urldecodepart，禁止再次 unquote 或 html.unescape）"""
    return normalize_bookpath(href)


def canonical_epub_path(href):
    """兼容接口：规范化已解码的 EPUB 容器路径（幂等，避免重复 unquote 或 html.unescape 损坏含 & / % 的文件名）"""
    return normalize_bookpath(href)


def _decode_css_escapes(text):
    """按 CSS Syntax Level 3 规范解码转义换行（CRLF/LF/CR/FF）、普通反斜杠转义与十六进制转义（\\XXXXXX）"""
    if not text or '\\' not in text:
        return text

    def _repl(m):
        if m.group('newline') is not None:
            return ''
        char_part = m.group('char')
        if char_part is not None:
            return char_part
        hex_part = m.group('hex')
        if hex_part is not None:
            cp = int(hex_part, 16)
            if cp == 0 or cp > 0x10FFFF or (0xD800 <= cp <= 0xDFFF):
                return '\ufffd'
            return chr(cp)
        return m.group(0)

    return _RE_CSS_ESCAPE.sub(_repl, text)


def normalize_epub_path(base_file_href, rel_url, is_css=False, allow_xml_entities=True):
    """根据基准文件路径解析相对或根绝对路径，返回 (规范化路径, query/hash后缀)"""
    if not rel_url:
        return "", ""

    unescaped_url = html.unescape(rel_url) if allow_xml_entities else rel_url
    if is_css and '\\' in unescaped_url:
        unescaped_url = _decode_css_escapes(unescaped_url)
    clean_url, extra_suffix = split_url_suffix(unescaped_url)
    unquoted = unquote(clean_url).replace('\\', '/').strip()

    if not unquoted or unquoted.lower().startswith(('data:', 'http:', 'https:', 'mailto:', 'javascript:', 'ftp:', '#')):
        return "", ""

    if unquoted.startswith('/'):
        norm_path = posixpath.normpath(unquoted.lstrip('/')).lstrip('/')
        while norm_path.startswith('../'):
            norm_path = norm_path[3:]
        norm_path = posixpath.normpath(norm_path).lstrip('/')
    elif base_file_href:
        base_dir = posixpath.dirname(normalize_bookpath(base_file_href))
        norm_path = posixpath.normpath(posixpath.join(base_dir, unquoted)).lstrip('/')
    else:
        norm_path = posixpath.normpath(unquoted).lstrip('/')

    if norm_path == '.':
        norm_path = ""

    return norm_path, extra_suffix


def get_relative_epub_path(from_file_href, target_book_path):
    """计算从 from_file_href 到 target_book_path 的 POSIX 相对路径（纯路径段计算，不依赖宿主 os.getcwd()）"""
    from_dir = posixpath.dirname(normalize_bookpath(from_file_href))
    target_norm = normalize_bookpath(target_book_path)
    if not target_norm:
        return ""
    if not from_dir:
        return target_norm
    from_parts = [p for p in from_dir.split('/') if p and p != '.']
    target_parts = [p for p in target_norm.split('/') if p and p != '.']
    common = 0
    max_common = min(len(from_parts), len(target_parts))
    while common < max_common and from_parts[common] == target_parts[common]:
        common += 1
    up_count = len(from_parts) - common
    rel_parts = ['..'] * up_count + target_parts[common:]
    return '/'.join(rel_parts) if rel_parts else '.'


def safe_decode_text(data, strict=False):
    """安全解析 XML/SVG/HTML/CSS 文本编码（支持 UTF-32/UTF-16/UTF-8 BOM、XML encoding 与 CSS @charset），返回 (decoded_text, is_bytes)"""
    if isinstance(data, str):
        return data, False
    if not isinstance(data, bytes):
        return str(data), False

    # 必须先检测 4 字节 UTF-32 BOM（UTF-32-LE 以 FF FE 00 00 开头，避免被误判为 UTF-16）
    if data.startswith((b'\xff\xfe\x00\x00', b'\x00\x00\xfe\xff')):
        try:
            return data.decode('utf-32'), True
        except UnicodeDecodeError as e:
            if strict:
                raise UnicodeDecodeError(e.encoding, e.object, e.start, e.end, f"UTF-32 文本解码失败: {e.reason}") from e

    if data.startswith((b'\xff\xfe', b'\xfe\xff')):
        try:
            return data.decode('utf-16'), True
        except UnicodeDecodeError as e:
            if strict:
                raise UnicodeDecodeError(e.encoding, e.object, e.start, e.end, f"UTF-16 文本解码失败: {e.reason}") from e

    if data.startswith(b'\xef\xbb\xbf'):
        try:
            return data.decode('utf-8-sig'), True
        except UnicodeDecodeError as e:
            if strict:
                raise UnicodeDecodeError(e.encoding, e.object, e.start, e.end, f"UTF-8 BOM 文本解码失败: {e.reason}") from e

    match = _RE_XML_ENC_BYTES.search(data) or _RE_CSS_CHARSET_BYTES.search(data)
    if match:
        enc = match.group(1).decode('ascii', errors='ignore').strip()
        if enc:
            try:
                return data.decode(enc), True
            except (UnicodeDecodeError, LookupError):
                pass

    try:
        return data.decode('utf-8'), True
    except UnicodeDecodeError as e:
        if strict:
            raise ValueError(f"无法按声明编码或 UTF-8 无损解码文本文件，已中止改写以防内容损坏: {e}") from e
        return data.decode('utf-8', errors='replace'), True


def update_xml_encoding_header(text, new_enc="utf-8"):
    """更新 XML 头部的 encoding 声明为 new_enc"""
    return _RE_XML_ENC_STR.sub(rf'\g<1>{new_enc}\g<3>', text, count=1)


def update_css_charset_header(text, new_enc="utf-8"):
    """更新 CSS 头部的 @charset 声明为 new_enc"""
    return _RE_CSS_CHARSET_STR.sub(rf'\g<1>{new_enc}\g<3>', text, count=1)


def get_resample_filter(cur_w, cur_h, new_w, new_h):
    """根据缩放比例动态选择重采样滤波器"""
    if Image is None:
        return None

    res_obj = getattr(Image, 'Resampling', Image)
    filter_box = getattr(res_obj, 'BOX', getattr(Image, 'BOX', getattr(Image, 'BILINEAR', 2)))
    filter_bicubic = getattr(res_obj, 'BICUBIC', getattr(Image, 'BICUBIC', 3))
    filter_lanczos = getattr(res_obj, 'LANCZOS', getattr(Image, 'LANCZOS', 1))

    if cur_w <= 0 or cur_h <= 0 or new_w <= 0 or new_h <= 0:
        return filter_lanczos

    scale_ratio = (new_w * new_h) / float(cur_w * cur_h)
    if scale_ratio < 0.25:
        return filter_box
    if scale_ratio < 0.6:
        return filter_bicubic
    return filter_lanczos


def _rotate_image_preserve_info(img, angle):
    """旋转图像：对 90/180/270 度使用无损 transpose，并完整保留 tRNS 透明信息，避免旋转后丢失透明通道"""
    if img is None:
        return img
    rot = int(angle) % 360
    if rot == 0:
        return img
    orig_trns = img.info.get('transparency')
    transpose_ns = getattr(Image, 'Transpose', Image)
    if rot == 90:
        out = img.transpose(getattr(transpose_ns, 'ROTATE_270', 4))
    elif rot == 180:
        out = img.transpose(getattr(transpose_ns, 'ROTATE_180', 3))
    elif rot == 270:
        out = img.transpose(getattr(transpose_ns, 'ROTATE_90', 2))
    else:
        if orig_trns is not None and img.mode in ('P', 'RGB', 'L'):
            work = img.convert('LA' if img.mode == 'L' else 'RGBA')
            return work.rotate(-rot, expand=True)
        return img.rotate(-rot, expand=True)
    if orig_trns is not None and 'transparency' not in out.info and out.mode == img.mode:
        out.info['transparency'] = orig_trns
    return out


def convert_cmyk_to_rgb(img, return_fallback=False):
    """转换 CMYK 印刷色彩空间为 RGB；当源图携带 ICC 但转换失败回退普通 RGB 时，通过 return_fallback 标记"""
    if img is None or img.mode != 'CMYK':
        return (img, False) if return_fallback else img

    icc = img.info.get('icc_profile')
    icc_fallback = False
    if icc:
        srgb_profile = _get_srgb_profile()
        if ImageCms is not None and srgb_profile is not None:
            try:
                in_profile = ImageCms.ImageCmsProfile(BytesIO(icc))
                out_img = ImageCms.profileToProfile(img, in_profile, srgb_profile, outputMode='RGB')
                return (out_img, False) if return_fallback else out_img
            except Exception:
                icc_fallback = True
        else:
            icc_fallback = True

    try:
        out_img = img.convert('RGB')
    except Exception:
        out_img = img
    return (out_img, icc_fallback) if return_fallback else out_img


def _append_png_color_chunks(pnginfo, gamma, srgb, chromaticity, has_icc):
    """将 PNG 色彩解释块 (gAMA / sRGB / cHRM) 写入 PngInfo，避免重编码后色彩解释丢失"""
    if PngImagePlugin is None:
        return pnginfo

    to_add = []
    if (
        not has_icc
        and isinstance(srgb, int)
        and not isinstance(srgb, bool)
        and 0 <= srgb <= 3
    ):
        to_add.append((b'sRGB', bytes([srgb])))
    if isinstance(gamma, (int, float)) and not isinstance(gamma, bool) and math.isfinite(gamma) and gamma > 0:
        gamma_int = max(1, min(0xFFFFFFFF, int(round(gamma * 100000.0))))
        to_add.append((b'gAMA', struct.pack('>I', gamma_int)))
    if (
        isinstance(chromaticity, (tuple, list))
        and len(chromaticity) == 8
        and all(isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(v) and v >= 0 for v in chromaticity)
    ):
        chrm_ints = [max(0, min(0xFFFFFFFF, int(round(v * 100000.0)))) for v in chromaticity]
        to_add.append((b'cHRM', struct.pack('>8I', *chrm_ints)))

    if not to_add:
        return pnginfo
    if pnginfo is None:
        pnginfo = PngImagePlugin.PngInfo()
    for cid, payload in to_add:
        pnginfo.add(cid, payload)
    return pnginfo


def _patch_jpeg_jfif_density(jpeg_bytes, jfif_unit, jfif_density):
    """在已编码的 JPEG APP0 JFIF 段中原地回写精确的 density units (0/1/2) 与 X/Y 密度，支持无单位密度比例 (unit=0)"""
    if not jpeg_bytes or len(jpeg_bytes) < 20 or jpeg_bytes[0:2] != b'\xff\xd8':
        return jpeg_bytes
    if jfif_unit not in (0, 1, 2):
        return jpeg_bytes
    try:
        x_den = max(1, min(65535, int(round(jfif_density[0]))))
        y_den = max(1, min(65535, int(round(jfif_density[1]))))
    except Exception:
        return jpeg_bytes

    out = bytearray(jpeg_bytes)
    n = len(out)
    pos = 2
    while pos < n:
        if out[pos] != 0xFF:
            break
        while pos < n and out[pos] == 0xFF:
            pos += 1
        if pos >= n:
            break
        marker = out[pos]
        pos += 1
        if marker in (0xD9, 0xDA):  # EOI / SOS
            break
        if marker == 0x01 or marker == 0xD8 or (0xD0 <= marker <= 0xD7):
            continue
        if pos + 2 > n:
            break
        seg_len = (out[pos] << 8) | out[pos + 1]
        if seg_len < 2 or pos + seg_len > n:
            break
        payload_start = pos + 2
        payload_len = seg_len - 2
        if marker == 0xE0 and payload_len >= 14 and out[payload_start:payload_start + 5] == b'JFIF\x00':
            out[payload_start + 7] = int(jfif_unit)
            struct.pack_into('>HH', out, payload_start + 8, x_den, y_den)
            return bytes(out)
        pos += seg_len
    return jpeg_bytes


def _image_has_transparency(img):
    """判断图像是否含透明通道（兼容 RGBA/LA/PA、info['transparency'] 与 P 模式 RGBA 调色板）"""
    if img is None:
        return False
    if img.mode in ('RGBA', 'LA', 'PA'):
        return True
    if 'transparency' in img.info and img.info.get('transparency') is not None:
        return True
    if img.mode == 'P':
        pal = getattr(img, 'palette', None)
        if pal is not None and getattr(pal, 'mode', None) == 'RGBA':
            return True
    return False


def _extract_png_text_info(img):
    """在图像变换前提取 PNG 的 tEXt/zTXt/iTXt 文本元数据并构造 PngInfo，供 strip_meta=False 时回写"""
    if img is None or PngImagePlugin is None:
        return None
    raw_text = getattr(img, 'text', None)
    if not raw_text or not isinstance(raw_text, dict):
        return None
    pnginfo = PngImagePlugin.PngInfo()
    has_chunk = False
    itxt_cls = getattr(PngImagePlugin, 'iTXt', None)
    for k, v in raw_text.items():
        if not isinstance(k, str) or v is None:
            continue
        if itxt_cls is not None and isinstance(v, itxt_cls):
            pnginfo.add_itxt(
                k,
                str(v),
                lang=getattr(v, 'lang', '') or '',
                tkey=getattr(v, 'tkey', '') or ''
            )
            has_chunk = True
        else:
            val_str = str(v)
            try:
                k.encode('latin-1')
                val_str.encode('latin-1')
                pnginfo.add_text(k, val_str)
            except UnicodeEncodeError:
                pnginfo.add_itxt(k, val_str)
            has_chunk = True
    return pnginfo if has_chunk else None


def convert_icc_to_srgb(img, icc_bytes=None):
    """
    将图像烘焙至 sRGB 色彩空间，返回 (converted_img, baked_ok)：
    - RGB/RGBA: 直接转换至 sRGB RGB/RGBA；
    - P: 优先转换调色板颜色并严格保留像素索引与 transparency 表；
    - PA: 分离逐像素 Alpha，仅对颜色通道做 ICC 转换后再合回 Alpha（输出 RGBA）；
    - L/LA: 灰度 ICC 烘焙至 sRGB 时显式输出 RGB/RGBA，不将灰度空间强行等同于 sRGB；
    - 转换失败时返回 (原图, False)，调用方据此避免误删原 ICC。
    """
    if img is None or ImageCms is None:
        return img, False
    icc = icc_bytes if icc_bytes is not None else img.info.get('icc_profile')
    if not icc:
        return img, False
    srgb_profile = _get_srgb_profile()
    if srgb_profile is None:
        return img, False
    try:
        in_profile = ImageCms.ImageCmsProfile(BytesIO(icc))
        in_cs = (getattr(in_profile.profile, 'xcolor_space', '') or '').strip().upper()

        if img.mode in ('RGB', 'RGBA'):
            if in_cs == 'GRAY':
                return img, False
            if img.mode == 'RGB' and img.info.get('transparency') is not None:
                # RGB 携带 PNG tRNS 关键色透明时，必须先展开 Alpha 并分离通道再做 ICC 变换，避免透明色失效或丢失
                rgba_img = img.convert('RGBA')
                alpha_ch = rgba_img.getchannel('A')
                rgb_srgb = ImageCms.profileToProfile(rgba_img.convert('RGB'), in_profile, srgb_profile, outputMode='RGB')
                rgb_srgb.putalpha(alpha_ch)
                return rgb_srgb, True
            return ImageCms.profileToProfile(img, in_profile, srgb_profile, outputMode=img.mode), True

        if img.mode == 'P':
            orig_transparency = img.info.get('transparency', None)
            pal_mode = img.palette.mode if getattr(img, 'palette', None) else 'RGB'
            if pal_mode == 'RGB' and in_cs != 'GRAY':
                raw_pal = img.getpalette()
                if raw_pal:
                    n_colors = len(raw_pal) // 3
                    if n_colors > 0:
                        pal_img = Image.frombytes('RGB', (n_colors, 1), bytes(raw_pal[:n_colors * 3]))
                        pal_srgb = ImageCms.profileToProfile(pal_img, in_profile, srgb_profile, outputMode='RGB')
                        out_p = img.copy()
                        out_p.putpalette(list(pal_srgb.tobytes()))
                        if orig_transparency is not None:
                            out_p.info['transparency'] = orig_transparency
                        return out_p, True
            elif pal_mode == 'RGBA' and in_cs != 'GRAY':
                raw_rgba_pal = None
                try:
                    raw_rgba_pal = img.getpalette('RGBA')
                except TypeError:
                    if getattr(img, 'palette', None) is not None and hasattr(img.palette, 'tobytes'):
                        raw_rgba_pal = list(img.palette.tobytes())
                if raw_rgba_pal:
                    n_colors = len(raw_rgba_pal) // 4
                    if n_colors > 0:
                        pal_img = Image.frombytes('RGBA', (n_colors, 1), bytes(raw_rgba_pal[:n_colors * 4]))
                        pal_srgb = ImageCms.profileToProfile(pal_img, in_profile, srgb_profile, outputMode='RGBA')
                        out_p = img.copy()
                        out_p.putpalette(pal_srgb.tobytes(), rawmode='RGBA')
                        if orig_transparency is not None:
                            out_p.info['transparency'] = orig_transparency
                        return out_p, True
            if orig_transparency is not None or pal_mode == 'RGBA':
                rgba_img = img.convert('RGBA')
                alpha_ch = rgba_img.getchannel('A')
                rgb_src = rgba_img.convert('L') if in_cs == 'GRAY' else rgba_img.convert('RGB')
                rgb_srgb = ImageCms.profileToProfile(rgb_src, in_profile, srgb_profile, outputMode='RGB')
                rgb_srgb.putalpha(alpha_ch)
                return rgb_srgb, True
            src_img = img.convert('L') if in_cs == 'GRAY' else img.convert('RGB')
            return ImageCms.profileToProfile(src_img, in_profile, srgb_profile, outputMode='RGB'), True

        if img.mode == 'PA':
            # 严格分离逐像素 Alpha，避免透明度混入色彩空间转换
            rgba_img = img.convert('RGBA')
            alpha_ch = rgba_img.getchannel('A')
            color_src = rgba_img.convert('L') if in_cs == 'GRAY' else rgba_img.convert('RGB')
            rgb_srgb = ImageCms.profileToProfile(color_src, in_profile, srgb_profile, outputMode='RGB')
            rgb_srgb.putalpha(alpha_ch)
            return rgb_srgb, True

        if img.mode == 'L':
            if img.info.get('transparency') is not None:
                # 灰度 L 携带 PNG tRNS 关键色透明时，先转为 LA 分离 Alpha 后再烘焙色彩，保留透明通道
                l_ch, a_ch = img.convert('LA').split()
                if in_cs == 'GRAY':
                    rgb_srgb = ImageCms.profileToProfile(l_ch, in_profile, srgb_profile, outputMode='RGB')
                else:
                    rgb_srgb = ImageCms.profileToProfile(l_ch.convert('RGB'), in_profile, srgb_profile, outputMode='RGB')
                rgb_srgb.putalpha(a_ch)
                return rgb_srgb, True
            if in_cs == 'GRAY':
                return ImageCms.profileToProfile(img, in_profile, srgb_profile, outputMode='RGB'), True
            return ImageCms.profileToProfile(img.convert('RGB'), in_profile, srgb_profile, outputMode='RGB'), True

        if img.mode == 'LA':
            l_ch, a_ch = img.split()
            if in_cs == 'GRAY':
                rgb_srgb = ImageCms.profileToProfile(l_ch, in_profile, srgb_profile, outputMode='RGB')
            else:
                rgb_srgb = ImageCms.profileToProfile(l_ch.convert('RGB'), in_profile, srgb_profile, outputMode='RGB')
            rgb_srgb.putalpha(a_ch)
            return rgb_srgb, True

        return img, False
    except Exception:
        return img, False


class LosslessCompatibilityError(ValueError):
    """严格无损模式下源图像与目标格式/操作不兼容时抛出的异常"""
    pass


_JPEG_APP1_META_PREFIXES = (
    b'Exif\x00\x00',
    b'http://ns.adobe.com/xap/1.0/\x00',
    b'http://ns.adobe.com/xmp/extension/\x00',
)
_JPEG_APP12_META_PREFIXES = (
    b'Ducky\x00',
    b'Picture Info',
)
_JPEG_APP13_META_PREFIXES = (
    b'Photoshop 3.0\x00',
    b'Adobe_Photoshop2.5:',
)


def strip_jpeg_metadata_lossless(raw_data):
    """
    在不解码、不重新量化 JPEG DCT 图像数据的前提下精准无损剥离已确认元数据段：
    - 仅剥离已识别的目标元数据段：COM (0xFE)、APP1 (EXIF / XMP / Extended XMP)、APP12 (Ducky / Picture Info)、APP13 (IPTC / Photoshop)；
    - 默认保留所有图像结构段（SOI/SOF*/DHT/DAC/DQT/DRI/DNL/SOS+ECS/EOI）、色彩关键段（APP0 JFIF、APP14 Adobe、APP2 ICC_PROFILE）及所有未知应用段；
    - 完整保留 MPF (APP2 MPF\x00) 及其后的段与 EOI 尾部关联图像数据，确保 MPF 内部相对偏移与附加图像不被破坏。
    返回: (stripped_bytes, removed_any)
    若 JPEG 段结构异常或截断，抛出 ValueError。
    """
    if not isinstance(raw_data, (bytes, bytearray)) or len(raw_data) < 4 or raw_data[0:2] != b'\xff\xd8':
        raise ValueError("不是有效的 JPEG 文件头 (缺少 SOI)")

    data = bytes(raw_data)
    n = len(data)
    out = bytearray(b'\xff\xd8')
    pos = 2
    removed_any = False
    saw_eoi = False
    saw_sos = False
    saw_mpf = False

    while pos < n:
        if data[pos] != 0xFF:
            raise ValueError(f"JPEG 段结构异常：偏移 {pos} 处期望 0xFF 标记")
        while pos < n and data[pos] == 0xFF:
            pos += 1
        if pos >= n:
            raise ValueError("JPEG 标记尾部截断")

        marker = data[pos]
        pos += 1

        if marker == 0xD9:  # EOI
            out.extend((0xFF, 0xD9))
            saw_eoi = True
            # 保留 EOI 后的尾部关联数据（如 MPF 附加图像、GainMap、Motion Photo 等），绝不盲目截断
            if pos < n:
                out.extend(data[pos:])
            break

        if marker == 0x01 or marker == 0xD8 or (0xD0 <= marker <= 0xD7):
            out.extend((0xFF, marker))
            continue

        if pos + 2 > n:
            raise ValueError(f"JPEG 段 0xFF{marker:02X} 长度字段截断")
        seg_len = (data[pos] << 8) | data[pos + 1]
        if seg_len < 2 or pos + seg_len > n:
            raise ValueError(f"JPEG 段 0xFF{marker:02X} 长度非法 ({seg_len})")
        seg_end = pos + seg_len

        if marker == 0xDA:  # SOS
            saw_sos = True
            out.extend((0xFF, marker))
            out.extend(data[pos:seg_end])
            pos = seg_end
            ecs_start = pos
            while pos < n:
                ff_idx = data.find(b'\xff', pos)
                if ff_idx == -1:
                    raise ValueError("JPEG 熵编码数据未找到结束标记 (EOI)")
                m_idx = ff_idx + 1
                while m_idx < n and data[m_idx] == 0xFF:
                    m_idx += 1
                if m_idx >= n:
                    raise ValueError("JPEG 熵编码数据尾部截断")
                next_m = data[m_idx]
                if next_m == 0x00 or (0xD0 <= next_m <= 0xD7):
                    pos = m_idx + 1
                    continue
                out.extend(data[ecs_start:ff_idx])
                pos = ff_idx
                break
            else:
                raise ValueError("JPEG 熵编码数据未正常结束")
        else:
            payload = data[pos + 2:seg_end]
            strip_seg = False
            if marker == 0xE2 and payload.startswith(b'MPF\x00'):
                # MPF 多图索引段及其后到 EOI 之间的字节偏移必须保持不变，整体保留
                saw_mpf = True
                strip_seg = False
            elif not saw_mpf:
                if marker == 0xFE:  # COM
                    strip_seg = True
                elif marker == 0xE1:  # APP1: 仅剥离已确认的 EXIF / XMP / Extended XMP
                    strip_seg = payload.startswith(_JPEG_APP1_META_PREFIXES)
                elif marker == 0xEC:  # APP12: 仅剥离已确认的 Ducky / Picture Info
                    strip_seg = payload.startswith(_JPEG_APP12_META_PREFIXES)
                elif marker == 0xED:  # APP13: 仅剥离已确认的 IPTC / Photoshop
                    strip_seg = payload.startswith(_JPEG_APP13_META_PREFIXES)
                # 其他 APP0 / APP2(ICC_PROFILE 等) / APP14 / 未知 APPn 默认全部保留

            if strip_seg:
                removed_any = True
            else:
                out.extend((0xFF, marker))
                out.extend(data[pos:seg_end])
            pos = seg_end

    if not saw_eoi or not saw_sos:
        raise ValueError("JPEG 缺少完整的图像扫描段 (SOS) 或结束标记 (EOI)")

    # 若图像包含 MPF 多图索引段，删除其前的 APP1/COM 会改变主图总长度导致 MPF Image 0 Size / 相对偏移错位，
    # 保守返回原始字节以保证多图与 UltraHDR GainMap 结构完好。
    if saw_mpf and removed_any:
        return data, False

    return bytes(out), removed_any


def has_strippable_jpeg_metadata(raw_data):
    """快速检测 JPEG 字节流中是否包含可无损剥离的元数据段"""
    if not raw_data:
        return False
    try:
        _, removed_any = strip_jpeg_metadata_lossless(raw_data)
        return removed_any
    except Exception:
        return False


def validate_strict_lossless_compatibility(img, target_fmt):
    """
    严格无损模式下校验源图像模式/位深/透明通道与目标格式的兼容性。
    不可保留原始像素精度时抛出 LosslessCompatibilityError，严禁静默归一化或降位深。
    """
    mode = img.mode
    pal_is_rgba = (mode == 'P' and getattr(getattr(img, 'palette', None), 'mode', None) == 'RGBA')
    has_trns = ('transparency' in img.info and img.info.get('transparency') is not None) or pal_is_rgba
    trns_val = img.info.get('transparency') if ('transparency' in img.info and img.info.get('transparency') is not None) else None

    if target_fmt == 'JPEG':
        raise LosslessCompatibilityError(
            f"严格无损模式拒绝处理：目标格式 JPEG 为有损编码格式，无法无损编码源模式 {mode}（不使用 Quality 参数冒充无损）"
        )

    if target_fmt == 'PNG':
        if mode in ('1', 'L', 'LA', 'P', 'PA', 'RGB', 'RGBA') or mode in _GRAY_16BIT_MODES:
            return
        raise LosslessCompatibilityError(
            f"严格无损模式拒绝转换：目标格式 PNG 无法无损保留源模式 {mode} 的原始像素精度（禁止静默归一化/降位深）"
        )

    if target_fmt == 'WEBP':
        if mode in ('1', 'L', 'LA', 'P', 'PA', 'RGB', 'RGBA'):
            icc_bytes = img.info.get('icc_profile')
            if icc_bytes and _get_icc_color_space(icc_bytes) == 'GRAY':
                raise LosslessCompatibilityError(
                    f"严格无损模式拒绝转换：目标格式 WEBP 仅支持 RGB/RGBA 色彩空间，无法无损保留源模式 {mode} 的灰度 ICC 配置文件"
                )
            return
        raise LosslessCompatibilityError(
            f"严格无损模式拒绝转换：目标格式 WEBP 仅支持 8 位 RGB/RGBA，无法无损保留源模式 {mode} 的位深或色彩空间"
        )

    if target_fmt == 'TIFF':
        if mode in ('1', 'L', 'LA', 'P', 'PA', 'RGB', 'RGBA', 'CMYK', 'I', 'F') or mode in _GRAY_16BIT_MODES:
            return
        raise LosslessCompatibilityError(
            f"严格无损模式拒绝转换：目标格式 TIFF 无法无损保留源模式 {mode} 的原始像素精度"
        )

    if target_fmt == 'BMP':
        if mode in ('1', 'L', 'RGB') or (mode == 'P' and not has_trns):
            return
        detail = "（含透明通道）" if (has_trns or mode in ('RGBA', 'LA', 'PA')) else " 的位深或色彩空间"
        raise LosslessCompatibilityError(
            f"严格无损模式拒绝转换：目标格式 BMP 无法无损保留源模式 {mode}{detail}"
        )

    if target_fmt == 'GIF':
        if mode in ('1', 'L') or (mode == 'P' and not pal_is_rgba and not isinstance(trns_val, (bytes, bytearray))):
            return
        raise LosslessCompatibilityError(
            f"严格无损模式拒绝转换：目标格式 GIF 无法无损保留源模式 {mode} 的颜色或透明精度"
        )

    raise LosslessCompatibilityError(
        f"严格无损模式拒绝转换：目标格式 {target_fmt} 未确认支持无损保留源模式 {mode}"
    )


def _detect_webp_encoding(raw_data):
    """
    零解码扫描 WebP RIFF Chunk 头，判定码流为有损 ('lossy', VP8 ) 还是无损 ('lossless', VP8L)。
    用于避免在「高级无损压缩」中将原本的有损 WebP 误重编码为体积暴涨数十倍的无损 WebP。
    """
    if not isinstance(raw_data, (bytes, bytearray)) or len(raw_data) < 20:
        return 'unknown'
    if raw_data[0:4] != b'RIFF' or raw_data[8:12] != b'WEBP':
        return 'unknown'
    n = len(raw_data)
    pos = 12
    while pos + 8 <= n:
        fourcc = raw_data[pos:pos + 4]
        chunk_size = struct.unpack_from('<I', raw_data, pos + 4)[0]
        if fourcc == b'VP8 ':
            return 'lossy'
        if fourcc == b'VP8L':
            return 'lossless'
        step = 8 + chunk_size + (chunk_size & 1)
        if step <= 8 or pos + step > n:
            break
        pos += step
    return 'unknown'


def _compute_scaled_size(cur_w, cur_h, opts):
    """按缩放参数精确计算目标尺寸 (new_w, new_h)，支持百分比/指定宽/指定高/限制长边及仅缩小不放大保护"""
    if not opts.get('do_scale') or cur_w <= 0 or cur_h <= 0:
        return cur_w, cur_h
    stype = opts.get('scale_type')
    no_upscale = bool(opts.get('no_upscale', False))
    if stype == "percent":
        pct = opts.get('scale_percent', 100)
        if pct == 100:
            return cur_w, cur_h
        factor = pct / 100.0
        return max(1, int(round(cur_w * factor))), max(1, int(round(cur_h * factor)))
    if stype == "width":
        val = max(1, int(opts.get('scale_width', cur_w)))
        if val == cur_w or (no_upscale and val >= cur_w):
            return cur_w, cur_h
        return val, max(1, int(round(cur_h * (val / float(cur_w)))))
    if stype == "height":
        val = max(1, int(opts.get('scale_height', cur_h)))
        if val == cur_h or (no_upscale and val >= cur_h):
            return cur_w, cur_h
        return max(1, int(round(cur_w * (val / float(cur_h))))), val
    if stype == "max_edge":
        longest = max(cur_w, cur_h)
        val = max(1, int(opts.get('scale_max_edge', longest)))
        if val == longest or (no_upscale and val >= longest):
            return cur_w, cur_h
        ratio = val / float(longest)
        if cur_w >= cur_h:
            return val, max(1, int(round(cur_h * ratio)))
        return max(1, int(round(cur_w * ratio))), val
    return cur_w, cur_h


def _tiff_has_privacy_metadata(img_obj):
    """判定 TIFF 是否包含除结构性 IFD 标签外的描述/隐私元数据，避免干净 TIFF 在 strip_meta=True 时被无意义重编码"""
    tag_v2 = getattr(img_obj, 'tag_v2', None)
    if tag_v2:
        for tag_id in tag_v2:
            if tag_id not in _TIFF_STRUCTURAL_TAGS:
                return True
        return False
    if hasattr(img_obj, 'getexif'):
        try:
            exif_obj = img_obj.getexif()
            if exif_obj:
                for tag_id in exif_obj:
                    if tag_id not in _TIFF_STRUCTURAL_TAGS:
                        return True
        except Exception:
            pass
    return False


def _extract_tiff_metadata(img_obj):
    """在图像变换前提取 TIFF 非结构性描述/元数据标签，构造 ImageFileDirectory_v2 供 strip_meta=False 时回写"""
    if TiffImagePlugin is None or img_obj is None:
        return None
    tag_v2 = getattr(img_obj, 'tag_v2', None)
    if not tag_v2:
        return None
    skip_tags = _TIFF_STRUCTURAL_TAGS | _TIFF_SUBIFD_POINTER_TAGS
    out_ifd = TiffImagePlugin.ImageFileDirectory_v2()
    has_any = False
    for tag_id, val in tag_v2.items():
        if tag_id in skip_tags or val is None:
            continue
        try:
            out_ifd[tag_id] = val
            has_any = True
        except Exception:
            pass
    return out_ifd if has_any else None


def _optimize_quantized_png_palette(pil_img, source_was_opaque=False):
    """
    压缩量化后 8 位调色板 PNG 的 PLTE / tRNS 开销（像素级 100% 等价）：
    - 裁剪尾端未使用的调色板项（自动触发 PNG 1/2/4-bit 位打包）；
    - 将 RGBA 调色板拆分为紧凑 RGB 调色板 + 最小化 tRNS（剔除尾端全不透明 0xFF 字节）；
    - 若原图或全部已用索引均不透明，彻底移除多余的 256 字节 tRNS 块，避免体积膨胀与误判透明图。
    """
    if pil_img is None or pil_img.mode != 'P':
        return pil_img
    extrema = pil_img.getextrema()
    if not extrema or not isinstance(extrema, tuple):
        return pil_img
    max_idx = extrema[1]
    if not isinstance(max_idx, int) or max_idx < 0:
        return pil_img
    n_used = min(256, max_idx + 1)

    pal = getattr(pil_img, 'palette', None)
    pal_mode = getattr(pal, 'mode', 'RGB') if pal is not None else 'RGB'

    if pal_mode == 'RGBA':
        raw_rgba = None
        try:
            raw_rgba = pil_img.getpalette('RGBA')
        except TypeError:
            if pal is not None and hasattr(pal, 'tobytes'):
                raw_rgba = list(pal.tobytes())
        if not raw_rgba or len(raw_rgba) < n_used * 4:
            return pil_img
        rgb_pal = bytearray(n_used * 3)
        trns = bytearray(n_used)
        for idx in range(n_used):
            base4 = idx * 4
            base3 = idx * 3
            rgb_pal[base3:base3 + 3] = raw_rgba[base4:base4 + 3]
            trns[idx] = raw_rgba[base4 + 3]
        out_p = pil_img.copy()
        out_p.putpalette(bytes(rgb_pal), rawmode='RGB')
        trimmed_trns = b"" if source_was_opaque else bytes(trns).rstrip(b'\xff')
        if trimmed_trns:
            out_p.info['transparency'] = trimmed_trns
        else:
            out_p.info.pop('transparency', None)
        return out_p

    raw_rgb = pil_img.getpalette()
    out_p = pil_img.copy()
    if raw_rgb and len(raw_rgb) > n_used * 3:
        out_p.putpalette(bytes(raw_rgb[:n_used * 3]), rawmode='RGB')
    if source_was_opaque:
        out_p.info.pop('transparency', None)
    elif 'transparency' in out_p.info:
        trns_val = out_p.info.get('transparency')
        if isinstance(trns_val, (bytes, bytearray)):
            trimmed_trns = bytes(trns_val[:n_used]).rstrip(b'\xff')
            if trimmed_trns:
                out_p.info['transparency'] = trimmed_trns
            else:
                out_p.info.pop('transparency', None)
    return out_p


def should_reencode_image(img_info, opts, img_obj, raw_data=None):
    """在不触发完整像素解码的前提下判定图片是否需要重新编码"""
    orig_fmt = (img_obj.format or img_info['format']).upper()
    if orig_fmt == 'JPG':
        orig_fmt = 'JPEG'

    target_fmt = (opts['conv_target'] if opts.get('do_conv') else orig_fmt).upper()
    if target_fmt == 'JPG':
        target_fmt = 'JPEG'

    exif_obj = None
    exif_rot_needed = False
    exif_swaps_wh = False
    if hasattr(img_obj, 'getexif'):
        try:
            exif_obj = img_obj.getexif()
            orient = exif_obj.get(0x0112, 1) if exif_obj else 1
            if orient not in (1, 0, None):
                exif_rot_needed = True
            if orient in (5, 6, 7, 8):
                exif_swaps_wh = True
        except Exception:
            pass

    rot = img_info.get('rotate', 0) % 360
    scale_changes = False
    if opts.get('do_scale'):
        cur_w, cur_h = img_obj.size
        if (rot in (90, 270)) ^ exif_swaps_wh:
            cur_w, cur_h = cur_h, cur_w
        new_w, new_h = _compute_scaled_size(cur_w, cur_h, opts)
        scale_changes = (new_w, new_h) != (cur_w, cur_h)

    # 若未启用任何像素修改或元数据清理操作（例如仅执行批量重命名），保持原图字节不动，避免对含 EXIF 方向或 CMYK 的图片静默有损重编码
    has_pixel_or_meta_op = bool(
        (opts.get('do_conv') and (target_fmt != orig_fmt or opts.get('conv_type') in ('quality', 'lossless')))
        or opts.get('do_qlty')
        or scale_changes
        or rot != 0
        or opts.get('do_lossless')
        or (opts.get('do_depth') and target_fmt == 'PNG')
        or opts.get('strip_meta')
    )
    if not has_pixel_or_meta_op:
        return False, target_fmt

    # 非显式格式转换时，“高级无损压缩”仅作用于可无损重压的格式（PNG / 无损 WebP / TIFF），
    # 对 JPEG、有损 WebP 及其他格式（ICO/BMP/GIF 等）自动直通跳过，避免体积暴涨或因单张图标中止整批
    is_adv_passthru_fmt = bool(
        opts.get('do_lossless')
        and not opts.get('do_conv')
        and (
            (orig_fmt == 'JPEG' and target_fmt == 'JPEG')
            or (orig_fmt == 'WEBP' and target_fmt == 'WEBP' and _detect_webp_encoding(raw_data) == 'lossy')
            or (orig_fmt not in ('PNG', 'WEBP', 'TIFF') and target_fmt == orig_fmt)
        )
    )
    if (
        is_adv_passthru_fmt
        and rot == 0
        and not scale_changes
        and not opts.get('strip_meta')
    ):
        return False, target_fmt

    if img_obj.mode == 'CMYK':
        return True, target_fmt

    if rot != 0 or exif_rot_needed:
        return True, target_fmt

    if opts.get('do_conv') and target_fmt != orig_fmt:
        return True, target_fmt

    if scale_changes:
        return True, target_fmt

    if opts.get('do_depth') and target_fmt == 'PNG' and img_obj.mode not in ('P', '1', 'L'):
        return True, target_fmt

    def _has_any_metadata():
        if orig_fmt == 'TIFF':
            if _tiff_has_privacy_metadata(img_obj):
                return True
        elif exif_obj:
            return True
        if getattr(img_obj, 'text', None):
            return True
        if any(k not in _STRUCTURAL_INFO_KEYS for k in img_obj.info):
            return True
        if orig_fmt == 'JPEG' and raw_data is not None and has_strippable_jpeg_metadata(raw_data):
            return True
        return False

    is_lossless_mode = bool(
        (opts.get('do_conv') and opts.get('conv_type') == 'lossless')
        or (opts.get('do_lossless') and not is_adv_passthru_fmt)
    )
    if target_fmt == 'JPEG' and is_lossless_mode and orig_fmt == 'JPEG':
        if not opts.get('strip_meta'):
            return False, target_fmt
        return _has_any_metadata(), target_fmt

    if (opts.get('do_qlty') or (opts.get('do_conv') and opts.get('conv_type') == 'quality')) and target_fmt in ('JPEG', 'WEBP'):
        return True, target_fmt

    if is_lossless_mode:
        return True, target_fmt

    if (
        (opts.get('do_qlty') or (opts.get('do_conv') and opts.get('conv_type') == 'quality'))
        and opts.get('auto_grayscale')
        and img_obj.mode not in ('L', 'LA', '1', 'F')
        and img_obj.mode not in _HIGH_BIT_GRAY_MODES
    ):
        return True, target_fmt

    if opts.get('strip_meta'):
        if _has_any_metadata():
            return True, target_fmt

    return False, target_fmt


def format_bytes(num_bytes):
    """格式化字节数为可读字符串 (B / KB / MB)"""
    abs_b = abs(num_bytes)
    sign = "-" if num_bytes < 0 else ""
    if abs_b < 1024:
        return f"{sign}{abs_b} B"
    if abs_b < 1024 * 1024:
        return f"{sign}{abs_b / 1024.0:.1f} KB"
    return f"{sign}{abs_b / (1024.0 * 1024.0):.2f} MB"


def _downscale_high_bit_gray_to_l(img):
    """
    将高位深灰度图按模式语义正确缩放至 8 位灰度 L：
    - 16 位无符号整数 (I;16*): 按 0..65535 线性映射到 0..255；
    - 32 位有符号整数 (I) 与 32 位浮点 (F): 安全处理负值、极值、NaN、+/-Inf 与常量图像，
      按有限像素值域 [min, max] 线性归一化到 0..255（NaN/-Inf -> 0，+Inf -> 255）。
    """
    if img.mode in _GRAY_16BIT_MODES:
        return img.point(lambda x: x * (255.0 / 65535.0)).convert('L')
    if img.mode in _GRAY_32BIT_MODES:
        lo, hi = img.getextrema()
        if isinstance(lo, float) and (not math.isfinite(lo) or not math.isfinite(hi)):
            pixels = list(img.get_flattened_data() if hasattr(img, 'get_flattened_data') else img.getdata())
            finite_vals = [v for v in pixels if math.isfinite(v)]
            if finite_vals:
                f_lo = min(finite_vals)
                f_hi = max(finite_vals)
            else:
                f_lo = f_hi = 0.0
            span = f_hi - f_lo
            buf = bytearray(len(pixels))
            for idx, v in enumerate(pixels):
                if math.isnan(v):
                    buf[idx] = 0
                elif math.isinf(v):
                    buf[idx] = 255 if v > 0 else 0
                elif span > 0.0:
                    val = int(round((v - f_lo) * (255.0 / span)))
                    buf[idx] = 0 if val < 0 else (255 if val > 255 else val)
                else:
                    val = int(round(f_lo))
                    buf[idx] = 0 if val < 0 else (255 if val > 255 else val)
            return Image.frombytes('L', img.size, bytes(buf))

        if hi > lo:
            span = float(hi) - float(lo)
            scale = 255.0 / span
            offset = -float(lo) * scale
            return img.point(lambda x, _s=scale, _o=offset: x * _s + _o).convert('L')
        const_val = max(0, min(255, int(round(lo))))
        return Image.new('L', img.size, const_val)
    return img.convert('L')


def _downscale_high_bit_gray_with_alpha(img):
    """将携带 tRNS 关键色透明的高位深灰度图（如 16 位 PNG I;16）安全缩放为 8 位 LA，完整保留灰度精度与透明通道"""
    l_img = _downscale_high_bit_gray_to_l(img)
    trns = img.info.get('transparency')
    if img.mode in _GRAY_16BIT_MODES and isinstance(trns, int) and 0 <= trns <= 65535:
        src16 = img if img.mode == 'I;16' else img.convert('I;16')
        # Pillow 对 I;16 的 point(callable) 仅拟合仿射线性变换，必须使用 65536 项精确查表生成 tRNS Alpha 掩码
        lut = [255] * 65536
        lut[trns] = 0
        try:
            alpha = src16.point(lut, 'L')
        except Exception:
            pixels = src16.get_flattened_data() if hasattr(src16, 'get_flattened_data') else src16.getdata()
            alpha = Image.frombytes('L', src16.size, bytes(0 if p == trns else 255 for p in pixels))
        return Image.merge('LA', (l_img, alpha))
    return l_img


def is_near_grayscale(img, tolerance=8):
    """
    快速检测图像是否为黑白或近灰度图像（任意像素色差超过容差即视为彩色）：
    1. 调色板 (P) 模式直接检查实际使用的至多 256 个调色板项，O(256) 避免整图展开；
    2. 大尺寸真彩图先执行 NEAREST 采样预检（采样像素均取自原图真实像素，零假阳性/零假阴性），
       彩色图可毫秒级快速拒绝，仅疑似灰度图再执行全分辨率精确校验。
    """
    if ImageChops is None or img is None or img.mode in ('L', 'LA', '1', 'F') or img.mode in _HIGH_BIT_GRAY_MODES:
        return False

    if img.mode == 'P':
        pal = getattr(img, 'palette', None)
        pal_mode = getattr(pal, 'mode', 'RGB') if pal is not None else 'RGB'
        if pal_mode in ('RGB', 'RGBA'):
            raw_pal = None
            stride = 3
            if pal_mode == 'RGBA':
                stride = 4
                try:
                    raw_pal = img.getpalette('RGBA')
                except TypeError:
                    if pal is not None and hasattr(pal, 'tobytes'):
                        raw_pal = list(pal.tobytes())
            else:
                raw_pal = img.getpalette()
            if raw_pal:
                n_pal = min(256, len(raw_pal) // stride)
                trns_info = img.info.get('transparency')
                colorful_indices = []
                for idx in range(n_pal):
                    if pal_mode == 'RGBA' and raw_pal[idx * stride + 3] == 0:
                        continue
                    if isinstance(trns_info, (bytes, bytearray)) and idx < len(trns_info) and trns_info[idx] == 0:
                        continue
                    if isinstance(trns_info, int) and idx == trns_info:
                        continue
                    rv, gv, bv = raw_pal[idx * stride], raw_pal[idx * stride + 1], raw_pal[idx * stride + 2]
                    if (
                        abs(rv - gv) > tolerance
                        or abs(rv - bv) > tolerance
                        or abs(gv - bv) > tolerance
                    ):
                        colorful_indices.append(idx)
                if not colorful_indices:
                    # 调色板全部条目均为灰度色（越界索引在转 RGB 时亦映射为纯黑），零像素扫描直通
                    return True
                w_p, h_p = img.size
                if w_p * h_p > 65536:
                    res_obj = getattr(Image, 'Resampling', Image)
                    nearest_filter = getattr(res_obj, 'NEAREST', getattr(Image, 'NEAREST', 0))
                    sample_hist = img.resize((min(w_p, 128), min(h_p, 128)), nearest_filter).histogram()
                    for idx in colorful_indices:
                        if idx < len(sample_hist) and sample_hist[idx] > 0:
                            return False
                hist = img.histogram()
                for idx in colorful_indices:
                    if idx < len(hist) and hist[idx] > 0:
                        return False
                return True

    def _channels_near_gray(im_obj):
        if _image_has_transparency(im_obj):
            rgba = im_obj.convert('RGBA') if im_obj.mode != 'RGBA' else im_obj
            r, g, b, a = rgba.split()
            vis_mask = a.point(lambda x: 255 if x > 0 else 0)
            if ImageChops.darker(ImageChops.difference(r, g), vis_mask).getextrema()[1] > tolerance:
                return False
            if ImageChops.darker(ImageChops.difference(r, b), vis_mask).getextrema()[1] > tolerance:
                return False
            return ImageChops.darker(ImageChops.difference(g, b), vis_mask).getextrema()[1] <= tolerance
        rgb = im_obj.convert('RGB') if im_obj.mode != 'RGB' else im_obj
        r, g, b = rgb.split()
        if ImageChops.difference(r, g).getextrema()[1] > tolerance:
            return False
        if ImageChops.difference(r, b).getextrema()[1] > tolerance:
            return False
        return ImageChops.difference(g, b).getextrema()[1] <= tolerance

    w, h = img.size
    if w * h > 65536 and img.mode in ('RGB', 'RGBA', 'RGBX'):
        res_obj = getattr(Image, 'Resampling', Image)
        nearest_filter = getattr(res_obj, 'NEAREST', getattr(Image, 'NEAREST', 0))
        sample = img.resize((min(w, 128), min(h, 128)), nearest_filter)
        if img.mode == 'RGB' and img.info.get('transparency') is not None:
            sample.info['transparency'] = img.info['transparency']
        if not _channels_near_gray(sample):
            return False

    return _channels_near_gray(img)


def encode_single_image(img_info, opts, raw_data, warnings_out=None):
    """
    统一的单图处理编码管线（供批处理与即时对比预览共用）。
    返回: (new_data_or_None, target_fmt, status)
    status 取值:
      - 'encoded'
      - 'encoded_lossy_meta_fallback' (仅剥离 JPEG 元数据时因存在方向旋转/CMYK/结构限制被迫回退为有损重编码)
      - 'skipped_animated'
      - 'skipped_no_change'
      - 'kept_original'
    """
    with Image.open(BytesIO(raw_data)) as img:
        if bool(getattr(img, 'is_animated', False)):
            return None, img_info['format'], 'skipped_animated'

        needs_reencode, target_fmt = should_reencode_image(img_info, opts, img, raw_data=raw_data)
        if not needs_reencode:
            return None, target_fmt, 'skipped_no_change'

        only_for_grayscale = False
        if (opts.get('do_qlty') or (opts.get('do_conv') and opts.get('conv_type') == 'quality')) and opts.get('auto_grayscale'):
            opts_no_gray = dict(opts, auto_grayscale=False)
            only_for_grayscale = not should_reencode_image(img_info, opts_no_gray, img, raw_data=raw_data)[0]

        # 在触发完整像素解码（exif_transpose / 色彩转换 / 旋转）之前先校验原始尺寸上限
        orig_w, orig_h = img.size
        if orig_w * orig_h > MAX_PIXELS:
            raise ValueError(f"原始图片尺寸超出安全上限 ({orig_w}×{orig_h} > {MAX_PIXELS} 像素)")

        orig_fmt = (img.format or img_info['format']).upper()
        if orig_fmt == 'JPG':
            orig_fmt = 'JPEG'
        was_cmyk = (img.mode == 'CMYK')
        was_gray_mode = (img.mode in ('L', 'LA', '1', 'F') or img.mode in _HIGH_BIT_GRAY_MODES)
        # 始终保留原始 ICC，由后续普通模式转换与严格无损 TIFF 保留 CMYK 路径分别决定烘焙或原样回写
        orig_icc = img.info.get('icc_profile')
        orig_tiff_compression = img.info.get('compression') if orig_fmt == 'TIFF' else None
        preserved_pnginfo = _extract_png_text_info(img) if (not opts.get('strip_meta') and target_fmt == 'PNG') else None
        preserved_tiffinfo = _extract_tiff_metadata(img) if (not opts.get('strip_meta') and orig_fmt == 'TIFF' and target_fmt == 'TIFF') else None

        # 在图像变换前快照 DPI / JFIF 密度、PNG 色彩解释块及结构性显示元数据
        orig_dpi = img.info.get('dpi')
        orig_jfif_unit = img.info.get('jfif_unit')
        orig_jfif_density = img.info.get('jfif_density')
        orig_progressive = bool(img.info.get('progressive') or img.info.get('progression'))
        orig_png_gamma = img.info.get('gamma') if orig_fmt == 'PNG' else None
        orig_png_srgb = img.info.get('srgb') if orig_fmt == 'PNG' else None
        orig_png_chrm = img.info.get('chromaticity') if orig_fmt == 'PNG' else None

        exif_rot_needed = False
        exif_swaps_wh = False
        if hasattr(img, 'getexif'):
            try:
                _raw_exif = img.getexif()
                _orient = _raw_exif.get(0x0112, 1) if _raw_exif else 1
                if _orient not in (1, 0, None):
                    exif_rot_needed = True
                if _orient in (5, 6, 7, 8):
                    exif_swaps_wh = True
            except Exception:
                pass

        rot_angle = img_info.get('rotate', 0) % 360
        scale_changes_size = False
        if opts.get('do_scale'):
            eff_w, eff_h = (orig_h, orig_w) if ((rot_angle in (90, 270)) ^ exif_swaps_wh) else (orig_w, orig_h)
            scaled_w, scaled_h = _compute_scaled_size(eff_w, eff_h, opts)
            scale_changes_size = (scaled_w, scaled_h) != (eff_w, eff_h)

        is_conv_lossless = bool(opts.get('do_conv') and opts.get('conv_type') == 'lossless')
        # 非显式格式转换时，高级无损压缩面板仅作用于无损格式（PNG / 无损 WebP / TIFF），
        # 不因混合列表中的 JPEG、有损 WebP 或 ICO/BMP/GIF 在叠加缩放/旋转/去元数据时强制无损编码或中止整批任务
        is_passthru_under_adv = (
            not is_conv_lossless
            and (
                (orig_fmt == 'JPEG' and target_fmt == 'JPEG')
                or (orig_fmt == 'WEBP' and target_fmt == 'WEBP' and _detect_webp_encoding(raw_data) == 'lossy')
                or (orig_fmt not in ('PNG', 'WEBP', 'TIFF') and target_fmt == orig_fmt)
            )
        )
        is_strict_lossless = bool(
            is_conv_lossless
            or (
                opts.get('do_lossless')
                and not (opts.get('do_depth') and target_fmt == 'PNG')
                and not is_passthru_under_adv
            )
        )

        # 仅剥离 JPEG 元数据时，优先采用不重新量化 DCT 图像数据的无损段剥离
        is_jpeg_strip_meta_only = (
            orig_fmt == 'JPEG'
            and target_fmt == 'JPEG'
            and bool(opts.get('strip_meta'))
            and not opts.get('do_qlty')
            and not (opts.get('do_conv') and opts.get('conv_type') == 'quality')
            and not scale_changes_size
            and rot_angle == 0
        )
        jpeg_lossy_meta_fallback = False

        if is_jpeg_strip_meta_only:
            if not exif_rot_needed and not was_cmyk:
                try:
                    stripped_data, removed_any = strip_jpeg_metadata_lossless(raw_data)
                    if not removed_any:
                        return None, 'JPEG', 'skipped_no_change'
                    # 校验剥离后的 JPEG 可完整解码
                    with Image.open(BytesIO(stripped_data)) as verify_im:
                        verify_im.load()
                    return stripped_data, 'JPEG', 'encoded'
                except Exception as strip_err:
                    if is_strict_lossless:
                        raise LosslessCompatibilityError(
                            f"严格无损模式拒绝处理：无法在不重新量化的前提下剥离 JPEG 元数据 ({strip_err})"
                        ) from strip_err
                    jpeg_lossy_meta_fallback = True
            else:
                if is_strict_lossless:
                    raise LosslessCompatibilityError(
                        "严格无损模式拒绝处理：该 JPEG 包含 EXIF 方向旋转或 CMYK 色彩空间，无法在不重新量化的前提下剥离元数据"
                    )
                jpeg_lossy_meta_fallback = True

        # 严格无损模式下校验源模式与目标格式位深/色彩兼容性；不可保留原始像素精度时明确拒绝
        if is_strict_lossless:
            validate_strict_lossless_compatibility(img, target_fmt)

        img = ImageOps.exif_transpose(img)
        preserved_exif = None
        if not opts.get('strip_meta') and hasattr(img, 'getexif'):
            try:
                exif_after_transpose = img.getexif()
                if exif_after_transpose:
                    preserved_exif = exif_after_transpose.tobytes()
            except Exception:
                pass

        # 严格无损模式下若目标格式为 TIFF 且源图为 CMYK，保留原始 CMYK 像素与原始 ICC，不做色彩空间转换
        cmyk_converted_to_rgb = False
        if not (is_strict_lossless and target_fmt == 'TIFF' and img.mode == 'CMYK'):
            if img.mode == 'CMYK':
                # 确保 convert_cmyk_to_rgb 能读取到原 CMYK ICC（exif_transpose 可能丢弃 info）
                if orig_icc and 'icc_profile' not in img.info:
                    img.info['icc_profile'] = orig_icc
                img, cmyk_icc_fallback = convert_cmyk_to_rgb(img, return_fallback=True)
                cmyk_converted_to_rgb = (img.mode != 'CMYK')
                if cmyk_icc_fallback and warnings_out is not None and 'cmyk_icc_fallback' not in warnings_out:
                    warnings_out.append('cmyk_icc_fallback')
        if img.mode == 'LAB' and not (is_strict_lossless and target_fmt == 'TIFF'):
            img = convert_lab_to_rgb(img)

        if rot_angle != 0:
            img = _rotate_image_preserve_info(img, rot_angle)

        cur_w, cur_h = img.size

        if opts.get('do_scale'):
            new_w, new_h = _compute_scaled_size(cur_w, cur_h, opts)

            if new_w * new_h > MAX_PIXELS:
                raise ValueError(f"缩放后尺寸超出安全上限 ({new_w}×{new_h} > {MAX_PIXELS} 像素)")

            if (new_w, new_h) != (cur_w, cur_h):
                if img.mode == 'P':
                    # 缩放本身会重采样像素，Pillow 对 P 模式执行 LANCZOS/BICUBIC/BOX 会退化为最近邻插值，先转真彩色以保证缩放画质
                    img = img.convert('RGBA' if _image_has_transparency(img) else 'RGB')
                elif img.mode in _HIGH_BIT_GRAY_MODES and _image_has_transparency(img) and not is_strict_lossless:
                    img = _downscale_high_bit_gray_with_alpha(img)
                elif img.mode in ('RGB', 'L') and _image_has_transparency(img):
                    # RGB/L 携带 PNG tRNS 关键色透明时直接重采样会产生关键色光晕且破坏透明匹配，先展开显式 Alpha 通道
                    img = img.convert('RGBA' if img.mode == 'RGB' else 'LA')
                    img.info.pop('transparency', None)
                img = img.resize((new_w, new_h), get_resample_filter(cur_w, cur_h, new_w, new_h))

        save_kwargs = {'format': target_fmt}

        # ICC 三阶段策略：保留 ICC / 烘焙 ICC / 仅在确认烘焙成功后剥离 ICC（转换失败时绝不静默丢弃）
        icc_baked_to_srgb = False
        icc_bake_failed = False

        def _try_bake_icc():
            nonlocal img, icc_baked_to_srgb, icc_bake_failed
            if orig_icc and not icc_baked_to_srgb and not cmyk_converted_to_rgb and img.mode != 'CMYK':
                baked_img, ok = convert_icc_to_srgb(img, orig_icc)
                if ok:
                    img = baked_img
                    icc_baked_to_srgb = True
                    icc_bake_failed = False
                else:
                    icc_bake_failed = True

        if opts.get('strip_meta'):
            # 严格无损模式下不烘焙 ICC（避免改写原始像素值），仅清除 EXIF/文本等非色彩元数据并保留 ICC
            if orig_icc and not is_strict_lossless:
                _try_bake_icc()
            # 保留 transparency 以免调色板 PNG / tRNS 透明通道丢失
            img.info = {k: img.info[k] for k in ('duration', 'loop', 'transparency') if k in img.info}
            if hasattr(img, 'getexif'):
                try:
                    exif = img.getexif()
                    if exif is not None:
                        exif.clear()
                except Exception:
                    pass
            if target_fmt in ('JPEG', 'WEBP'):
                save_kwargs['exif'] = b""
            # 仅在未携带原 ICC 或已成功烘焙至 sRGB 时剥离 ICC；严格无损或烘焙失败时保留原 ICC
            if not is_strict_lossless and not icc_bake_failed and target_fmt in ('JPEG', 'WEBP'):
                save_kwargs['icc_profile'] = None
        elif orig_icc and target_fmt not in ('JPEG', 'WEBP', 'PNG', 'TIFF') and not is_strict_lossless:
            # 目标格式不支持回写 ICC Profile（如 BMP/GIF），非严格无损模式下先尝试烘焙到 sRGB
            _try_bake_icc()

        has_transparency = _image_has_transparency(img)

        if is_strict_lossless:
            # 严格无损模式：仅执行无损等价表示转换，严禁任何降位深、归一化或丢弃透明通道操作
            if target_fmt == 'PNG':
                if img.mode in _GRAY_16BIT_MODES and img.mode != 'I;16':
                    img = img.convert('I;16')
                elif img.mode == 'PA':
                    img = img.convert('RGBA')
            elif target_fmt == 'TIFF':
                if img.mode in _GRAY_16BIT_MODES and img.mode != 'I;16':
                    img = img.convert('I;16')
                elif has_transparency and img.mode in ('P', 'RGB', 'L'):
                    # TIFF 不保存调色板/关键色 tRNS 表，展开为显式 Alpha 以无损保留透明通道
                    img = img.convert('LA' if img.mode == 'L' else 'RGBA')
                    img.info.pop('transparency', None)
            elif target_fmt == 'WEBP':
                if has_transparency and img.mode != 'RGBA':
                    # WEBP 仅支持 8 位 RGB/RGBA，携带 tRNS 或 LA/PA 的透明图必须统一展开为 RGBA
                    img = img.convert('RGBA')
                    img.info.pop('transparency', None)
            # BMP / GIF 保持已通过严格无损校验的原始模式
        else:
            if target_fmt == 'JPEG':
                if img.mode in _HIGH_BIT_GRAY_MODES:
                    img = _downscale_high_bit_gray_with_alpha(img) if has_transparency else _downscale_high_bit_gray_to_l(img)
                if has_transparency:
                    if orig_icc and not icc_baked_to_srgb and img.mode in ('P', 'PA', 'LA', 'L'):
                        _try_bake_icc()
                    bg = Image.new('RGB', img.size, (255, 255, 255))
                    rgba_img = img.convert('RGBA')
                    bg.paste(rgba_img, mask=rgba_img.split()[3])
                    img = bg
                elif img.mode not in ('RGB', 'L'):
                    if orig_icc and not icc_baked_to_srgb and img.mode in ('P', 'PA'):
                        _try_bake_icc()
                    img = img.convert('RGB')
            elif target_fmt == 'PNG':
                # PNG 原生支持 16 位灰度 (I;16*) 与 1 位二值图 (1)；32 位 I/F 需归一化降到 8 位 L
                if img.mode in _GRAY_32BIT_MODES:
                    img = _downscale_high_bit_gray_to_l(img)
                elif img.mode in _GRAY_16BIT_MODES and img.mode != 'I;16':
                    img = img.convert('I;16')
                elif img.mode not in ('RGB', 'RGBA', 'P', 'L', 'LA', '1', 'I;16'):
                    img = img.convert('RGBA')
            elif target_fmt == 'TIFF':
                # TIFF 明确保留 1 位二值 (1)、16 位灰度 (I;16*)、32 位整数灰度 (I) 与 32 位浮点灰度 (F)
                if img.mode in _GRAY_16BIT_MODES and img.mode != 'I;16':
                    img = img.convert('I;16')
                elif has_transparency and img.mode in ('P', 'RGB', 'L'):
                    img = img.convert('LA' if img.mode == 'L' else 'RGBA')
                    img.info.pop('transparency', None)
                elif img.mode not in _TIFF_NATIVE_MODES:
                    img = img.convert('RGBA')
            elif target_fmt == 'BMP':
                # Pillow 的 BMP 编码器不支持 LA 模式及 PNG tRNS 关键色透明
                if img.mode in _HIGH_BIT_GRAY_MODES:
                    img = _downscale_high_bit_gray_with_alpha(img) if has_transparency else _downscale_high_bit_gray_to_l(img)
                elif (has_transparency and img.mode != 'RGBA') or img.mode == 'LA' or img.mode not in ('RGB', 'RGBA', 'P', 'L', '1'):
                    if orig_icc and not icc_baked_to_srgb and img.mode in ('L', 'LA', 'P', 'PA'):
                        _try_bake_icc()
                    img = img.convert('RGBA')
                    img.info.pop('transparency', None)
                if img.mode == 'LA':
                    img = img.convert('RGBA')
            elif target_fmt == 'WEBP':
                if img.mode in _HIGH_BIT_GRAY_MODES:
                    img = _downscale_high_bit_gray_with_alpha(img) if has_transparency else _downscale_high_bit_gray_to_l(img)
                # WebP 编码器始终输出 3/4 通道 RGB/RGBA，携带灰度 ICC 时必须先烘焙至 sRGB，严禁将 GRAY ICC 写入 RGB WebP
                if orig_icc and not icc_baked_to_srgb and (was_gray_mode or _get_icc_color_space(orig_icc) == 'GRAY'):
                    _try_bake_icc()
                elif has_transparency and img.mode != 'RGBA':
                    if orig_icc and not icc_baked_to_srgb and img.mode in ('L', 'LA', 'P', 'PA'):
                        _try_bake_icc()
                    # WEBP 不识别 RGB/L 的 tRNS 关键色透明，需先展开为 RGBA 防止透明背景变实色
                    img = img.convert('RGBA')
                    img.info.pop('transparency', None)
                elif img.mode not in ('RGB', 'RGBA', 'P', 'L', 'LA'):
                    if orig_icc and not icc_baked_to_srgb and img.mode in ('L', 'LA', 'P', 'PA'):
                        _try_bake_icc()
                    img = img.convert('RGBA')
                if has_transparency and img.mode != 'RGBA':
                    img = img.convert('RGBA')
                    img.info.pop('transparency', None)
            else:
                if img.mode in _HIGH_BIT_GRAY_MODES:
                    img = _downscale_high_bit_gray_with_alpha(img) if has_transparency else _downscale_high_bit_gray_to_l(img)
                elif img.mode not in ('RGB', 'RGBA', 'P', 'L', 'LA'):
                    img = img.convert('RGBA')

        # 黑白/灰度图自动降色（质量压缩或非无损格式转化启用时生效，保留调色板/Alpha 透明通道）
        converted_to_gray = False
        if (opts.get('do_qlty') or (opts.get('do_conv') and not is_strict_lossless)) and opts.get('auto_grayscale'):
            if is_near_grayscale(img):
                if orig_icc and not icc_baked_to_srgb:
                    _try_bake_icc()
                if target_fmt == 'JPEG':
                    img = img.convert('L')
                    converted_to_gray = True
                elif _image_has_transparency(img):
                    rgba_tmp = img.convert('RGBA') if img.mode != 'RGBA' else img
                    alpha = rgba_tmp.getchannel('A')
                    if alpha.getextrema()[0] == 255:
                        img = rgba_tmp.convert('L')
                        img.info.pop('transparency', None)
                        converted_to_gray = True
                    elif target_fmt in ('BMP', 'GIF', 'WEBP'):
                        # BMP/GIF 不支持无损保存 LA 透明灰度，WEBP 会将 LA 扩回 RGBA，含透明通道时跳过灰度降色
                        if only_for_grayscale:
                            return None, target_fmt, 'skipped_no_change'
                    else:
                        img = rgba_tmp.convert('LA')
                        img.info.pop('transparency', None)
                        converted_to_gray = True
                else:
                    img = img.convert('L')
                    img.info.pop('transparency', None)
                    converted_to_gray = True
            elif only_for_grayscale:
                return None, target_fmt, 'skipped_no_change'

        if opts.get('do_depth') and target_fmt == 'PNG' and img.mode not in ('P', '1', 'L'):
            if orig_icc and not icc_baked_to_srgb and was_gray_mode:
                _try_bake_icc()
            if img.mode in _HIGH_BIT_GRAY_MODES:
                img = _downscale_high_bit_gray_to_l(img)
            if img.mode not in ('P', '1', 'L'):
                source_was_opaque = not _image_has_transparency(img)

                def _fallback_quantize_png(pil_img):
                    if _image_has_transparency(pil_img):
                        fastoctree = getattr(getattr(Image, 'Quantize', Image), 'FASTOCTREE', 2)
                        return pil_img.convert('RGBA').quantize(colors=256, method=fastoctree)
                    adaptive_pal = getattr(getattr(Image, 'Palette', Image), 'ADAPTIVE', 1)
                    return pil_img.convert('P', palette=adaptive_pal, colors=256)

                if HAS_IMAGEQUANT and imagequant is not None:
                    try:
                        iq_src = img if img.mode == 'RGBA' else img.convert('RGBA')
                        img = imagequant.quantize_pil_image(iq_src, max_quality=100)
                    except Exception:
                        img = _fallback_quantize_png(img)
                else:
                    img = _fallback_quantize_png(img)

                img = _optimize_quantized_png_palette(img, source_was_opaque=source_was_opaque)

        if opts.get('do_conv') and opts.get('conv_type') == 'quality':
            if target_fmt == 'JPEG':
                save_kwargs['quality'] = min(95, max(5, int(opts['conv_qlty'])))
            elif target_fmt == 'WEBP':
                save_kwargs['quality'] = opts['conv_qlty']
        elif opts.get('do_qlty'):
            if target_fmt == 'JPEG':
                save_kwargs['quality'] = min(95, max(5, int(opts['jpg_qlty'])))
            elif target_fmt == 'WEBP':
                save_kwargs['quality'] = opts['webp_qlty']

        # JPEG 统一启用无损霍夫曼表优化（像素严格等价，可额外减少 3%~30% 体积）；按需启用渐进式编码
        if target_fmt == 'JPEG':
            save_kwargs['optimize'] = True
            if opts.get('progressive_jpeg'):
                save_kwargs['progressive'] = True

        if is_conv_lossless or (opts.get('do_lossless') and not is_passthru_under_adv):
            lvl = opts['conv_lossless_level'] if is_conv_lossless else opts['lossless_level']
            if target_fmt == 'JPEG':
                # 双重保险：严格无损模式绝不允许将 Quality 90/95 当作 JPEG 无损编码
                raise LosslessCompatibilityError(
                    "严格无损模式不支持将 JPEG 有损重编码当作无损输出"
                )
            elif target_fmt == 'PNG':
                lvl_clamped = max(0, min(9, lvl))
                save_kwargs['compress_level'] = lvl_clamped
                if lvl_clamped >= 9:
                    save_kwargs['optimize'] = True
            elif target_fmt == 'WEBP':
                save_kwargs['lossless'] = True
                if _get_pillow_version_tuple() >= (9, 4, 0):
                    save_kwargs['exact'] = True
                elif warnings_out is not None and 'webp_exact_fallback' not in warnings_out:
                    warnings_out.append('webp_exact_fallback')
                lvl_idx = max(0, min(9, int(lvl)))
                webp_method, webp_effort_qlty = _WEBP_LOSSLESS_PRESETS[lvl_idx]
                save_kwargs['method'] = webp_method
                save_kwargs['quality'] = webp_effort_qlty
            elif target_fmt == 'TIFF':
                lvl_clamped = max(0, min(9, int(lvl)))
                orig_comp_low = str(orig_tiff_compression or '').strip().lower()
                if lvl_clamped >= 4 or orig_comp_low in _TIFF_LOSSY_COMPRESSIONS:
                    save_kwargs['compression'] = 'tiff_deflate'
                elif lvl_clamped >= 1 or not orig_comp_low or orig_comp_low in ('raw', 'none'):
                    save_kwargs['compression'] = 'tiff_lzw'

        # 未显式指定质量/无损参数时（如仅旋转、仅缩放或无法无损剥离元数据而回退有损重编码）
        if target_fmt == 'JPEG' and 'quality' not in save_kwargs:
            save_kwargs['quality'] = 90 if orig_fmt == 'JPEG' else 95
            save_kwargs['optimize'] = True
        elif target_fmt == 'WEBP' and 'quality' not in save_kwargs and not save_kwargs.get('lossless'):
            save_kwargs['quality'] = 95
        elif target_fmt == 'PNG' and 'optimize' not in save_kwargs and 'compress_level' not in save_kwargs:
            save_kwargs['optimize'] = True
        if target_fmt == 'WEBP' and not save_kwargs.get('lossless'):
            save_kwargs.setdefault('method', 5)
        elif target_fmt == 'TIFF' and 'compression' not in save_kwargs:
            orig_comp_low = str(orig_tiff_compression or '').strip().lower()
            if is_strict_lossless and (not orig_comp_low or orig_comp_low in _TIFF_LOSSY_COMPRESSIONS):
                # 严格无损模式下绝不沿用原始 TIFF 的有损压缩（如 jpeg/webp/ojpeg）
                save_kwargs['compression'] = 'tiff_deflate'
            elif orig_tiff_compression:
                save_kwargs['compression'] = orig_tiff_compression

        # 低色数 8 位调色板 PNG 显式位深打包（像素级严格等价，即使未开启 optimize=True 也可触发 1/2/4-bit 打包）
        if target_fmt == 'PNG' and img.mode == 'P' and 'bits' not in save_kwargs:
            try:
                p_extrema = img.getextrema()
                if isinstance(p_extrema, tuple) and isinstance(p_extrema[1], int) and p_extrema[1] >= 0:
                    n_used_idx = p_extrema[1] + 1
                    if n_used_idx <= 2:
                        save_kwargs['bits'] = 1
                    elif n_used_idx <= 4:
                        save_kwargs['bits'] = 2
                    elif n_used_idx <= 16:
                        save_kwargs['bits'] = 4
            except Exception:
                pass

        # ICC 回写与剥离最终判定：
        # 1) 已成功烘焙至 sRGB 或发生不兼容模式切换：移除原 ICC；
        # 2) 未勾选去元数据且兼容（或严格无损保留原像素）：显式回写原 ICC；
        # 3) 勾选去元数据但 ICC 烘焙失败且兼容：保留原 ICC（仅清除 EXIF/文本等非色彩元数据）；
        # 4) ICC 烘焙失败且目标格式/模式无法保留原 ICC：中止转换，严禁静默丢弃导致偏色。
        is_gray_now = (img.mode in ('L', 'LA', '1', 'F') or img.mode in _HIGH_BIT_GRAY_MODES)
        is_gray_output = is_gray_now and (target_fmt != 'WEBP')
        is_cmyk_now = (img.mode == 'CMYK')
        icc_mode_compatible = (
            (not icc_baked_to_srgb)
            and (not cmyk_converted_to_rgb)
            and (not converted_to_gray)
            and (was_gray_mode == is_gray_output)
            and (was_cmyk == is_cmyk_now)
        )
        should_keep_icc = (
            bool(orig_icc)
            and icc_mode_compatible
            and target_fmt in ('JPEG', 'WEBP', 'PNG', 'TIFF')
            and (not opts.get('strip_meta') or icc_bake_failed or is_strict_lossless)
        )
        if icc_bake_failed and not should_keep_icc:
            raise ValueError(
                f"ICC 色彩配置文件烘焙至 sRGB 失败，且目标格式 {target_fmt}（模式 {img.mode}）无法保留原 ICC，已中止转换以防止色彩偏移"
            )
        if should_keep_icc:
            save_kwargs['icc_profile'] = orig_icc
        else:
            img.info.pop('icc_profile', None)
            if target_fmt in ('JPEG', 'WEBP'):
                save_kwargs['icc_profile'] = None

        # PNG 色彩解释块 (gAMA / sRGB / cHRM)：
        # - 未发生色彩空间烘焙/CMYK 转 RGB 时，保留原 PNG 色彩解释块，防止色彩解释在重编码中静默丢失；
        # - 若已明确烘焙至 sRGB 或 CMYK 转 sRGB，则像素已处于标准 sRGB 空间，不再携带旧 gAMA/cHRM，
        #   在 strip_meta=False 时写入 sRGB(0) 块明确标识目标色彩空间。
        if target_fmt == 'PNG':
            pnginfo_out = preserved_pnginfo if not opts.get('strip_meta') else None
            if not icc_baked_to_srgb and not cmyk_converted_to_rgb:
                pnginfo_out = _append_png_color_chunks(
                    pnginfo_out,
                    orig_png_gamma,
                    orig_png_srgb,
                    orig_png_chrm,
                    has_icc=should_keep_icc,
                )
            elif not opts.get('strip_meta') and not should_keep_icc:
                pnginfo_out = _append_png_color_chunks(
                    pnginfo_out,
                    None,
                    0,
                    None,
                    has_icc=False,
                )
            if pnginfo_out is not None:
                save_kwargs['pnginfo'] = pnginfo_out

        pending_jfif_patch = None
        if not opts.get('strip_meta'):
            if target_fmt == 'TIFF':
                if preserved_tiffinfo:
                    save_kwargs['tiffinfo'] = preserved_tiffinfo
            elif preserved_exif and target_fmt in ('JPEG', 'WEBP', 'PNG'):
                if target_fmt == 'JPEG' and len(preserved_exif) > 65533:
                    # JPEG APP1 段硬性上限为 65533 字节；优先剔除超大私有/注释标签后重试，仍超限时安全省略并提示用户
                    trimmed_exif = None
                    try:
                        ex_obj = Image.Exif()
                        ex_obj.load(preserved_exif)
                        for k in list(ex_obj.keys()):
                            v = ex_obj.get(k)
                            if isinstance(v, (bytes, bytearray, str)) and len(v) > 8192:
                                del ex_obj[k]
                        cand = ex_obj.tobytes()
                        if len(cand) <= 65533:
                            trimmed_exif = cand
                    except Exception:
                        trimmed_exif = None
                    if trimmed_exif:
                        save_kwargs['exif'] = trimmed_exif
                    if warnings_out is not None and 'jpeg_exif_too_long' not in warnings_out:
                        warnings_out.append('jpeg_exif_too_long')
                else:
                    save_kwargs['exif'] = preserved_exif

        # 保留结构性显示控制元数据：DPI / JFIF 密度（含 unit=0 比例与 unit=2 每厘米像素）及渐进式编码标记（非隐私元数据）
        swapped_axes = bool((rot_angle in (90, 270)) ^ exif_swaps_wh)
        valid_dpi = None
        if (
            isinstance(orig_dpi, (tuple, list))
            and len(orig_dpi) == 2
            and all(isinstance(v, (int, float)) and math.isfinite(v) and v > 0 for v in orig_dpi)
        ):
            valid_dpi = (float(orig_dpi[1]), float(orig_dpi[0])) if swapped_axes else (float(orig_dpi[0]), float(orig_dpi[1]))

        if target_fmt == 'JPEG':
            valid_jfif_density = (
                isinstance(orig_jfif_density, (tuple, list))
                and len(orig_jfif_density) == 2
                and all(isinstance(v, (int, float)) and math.isfinite(v) and v > 0 for v in orig_jfif_density)
            )
            if orig_jfif_unit in (0, 1, 2) and valid_jfif_density:
                jd = (
                    (max(1, min(65535, int(round(orig_jfif_density[1])))), max(1, min(65535, int(round(orig_jfif_density[0])))))
                    if swapped_axes
                    else (max(1, min(65535, int(round(orig_jfif_density[0])))), max(1, min(65535, int(round(orig_jfif_density[1])))))
                )
                if orig_jfif_unit == 1:
                    save_kwargs['dpi'] = jd
                else:
                    # unit=0（无单位密度比例）或 unit=2（每厘米像素数）：Pillow save() 无法直接写入，编码后原地回写 APP0 JFIF
                    pending_jfif_patch = (int(orig_jfif_unit), jd)
            elif valid_dpi is not None:
                save_kwargs['dpi'] = (max(1, int(round(valid_dpi[0]))), max(1, int(round(valid_dpi[1]))))
            if orig_progressive:
                save_kwargs['progressive'] = True
        elif target_fmt in ('PNG', 'TIFF', 'BMP') and valid_dpi is not None:
            save_kwargs['dpi'] = valid_dpi

        if target_fmt == 'WEBP' and (img.width > 16383 or img.height > 16383):
            raise ValueError(
                f"图片尺寸 ({img.width}×{img.height}) 超出 WebP 格式单边上限 (16383 px)，请先启用缩放或选择其他格式"
            )
        if target_fmt == 'JPEG' and (img.width > 65535 or img.height > 65535):
            raise ValueError(
                f"图片尺寸 ({img.width}×{img.height}) 超出 JPEG 格式单边上限 (65535 px)"
            )

        out_io = BytesIO()
        try:
            img.save(out_io, **save_kwargs)
        except Exception as save_err:
            # 1) 某些 TIFF 压缩方式（如 jpeg/packbits）可能不兼容 16/32 位模式，回退无压缩 raw 保存以保精度
            # 2) 低版本 Pillow/libwebp 不支持 exact 参数时，回退常规无损 WebP 并记录提示
            if target_fmt == 'TIFF' and 'compression' in save_kwargs:
                save_kwargs.pop('compression', None)
                out_io = BytesIO()
                img.save(out_io, **save_kwargs)
            elif target_fmt == 'WEBP' and 'exact' in save_kwargs:
                save_kwargs.pop('exact', None)
                if warnings_out is not None and 'webp_exact_fallback' not in warnings_out:
                    warnings_out.append('webp_exact_fallback')
                out_io = BytesIO()
                img.save(out_io, **save_kwargs)
            elif target_fmt == 'PNG' and 'bits' in save_kwargs:
                save_kwargs.pop('bits', None)
                out_io = BytesIO()
                img.save(out_io, **save_kwargs)
            elif target_fmt == 'JPEG' and 'exif' in save_kwargs and 'exif' in str(save_err).lower():
                save_kwargs.pop('exif', None)
                if warnings_out is not None and 'jpeg_exif_too_long' not in warnings_out:
                    warnings_out.append('jpeg_exif_too_long')
                out_io = BytesIO()
                img.save(out_io, **save_kwargs)
            else:
                raise
        new_data = out_io.getvalue()

        if pending_jfif_patch is not None and target_fmt == 'JPEG':
            new_data = _patch_jpeg_jfif_density(new_data, pending_jfif_patch[0], pending_jfif_patch[1])

        # 防压缩体积膨胀保护：
        # 1) 质量压缩开启 keep_smaller 时；
        # 2) 高级无损压缩（含位深压缩）在不改变格式/尺寸/旋转/去元数据且无方向/CMYK纠偏时；
        # 3) 格式转化显式开启 conv_keep_smaller 且无方向/CMYK纠偏、无缩放/旋转/去元数据时；
        # 若重编码后体积不小于原图，直接保留原图字节与原格式。
        should_protect_qlty = bool(
            opts.get('do_qlty')
            and opts.get('keep_smaller')
            and not exif_rot_needed
            and not cmyk_converted_to_rgb
        )
        should_protect_lossless = bool(
            opts.get('do_lossless')
            and not exif_rot_needed
            and not cmyk_converted_to_rgb
        )
        should_protect_conv = bool(
            opts.get('do_conv')
            and opts.get('conv_keep_smaller')
            and not exif_rot_needed
            and not cmyk_converted_to_rgb
        )
        if (
            (
                ((should_protect_qlty or should_protect_lossless) and not opts.get('do_conv'))
                or should_protect_conv
            )
            and not opts.get('strip_meta')
            and not scale_changes_size
            and rot_angle == 0
            and len(new_data) >= len(raw_data)
        ):
            return None, orig_fmt, 'kept_original'

        final_status = 'encoded_lossy_meta_fallback' if jpeg_lossy_meta_fallback else 'encoded'
        return new_data, target_fmt, final_status


def _get_pillow_version_tuple():
    """解析当前 Pillow 版本号为三元组 (major, minor, patch)"""
    if PIL is None:
        return (0, 0, 0)
    ver_str = getattr(PIL, '__version__', '')
    match = re.search(r'^(\d+)\.(\d+)(?:\.(\d+))?', str(ver_str))
    if not match:
        return (0, 0, 0)
    return (int(match.group(1)), int(match.group(2)), int(match.group(3) or 0))


class _DaemonTask:
    """轻量级守护线程任务句柄（兼容 done()/exception() 查询，不注册至 concurrent.futures 全局退出阻塞表）"""

    def __init__(self):
        self._done = False
        self._cancelled = False
        self._exc = None
        self._lock = threading.Lock()

    def done(self):
        return self._done

    def cancel(self):
        with self._lock:
            if self._done:
                return False
            self._cancelled = True
            self._done = True
            return True

    def exception(self):
        return self._exc

    def _finish(self, exc=None):
        with self._lock:
            self._exc = exc
            self._done = True


class _DaemonWorkerPool:
    """
    基于纯守护线程 (daemon=True) 的工作池：
    - 避免 Python 退出时 concurrent.futures.thread._python_exit 无限阻塞等待正在处理大图的取消任务；
    - 配合纯函数 Worker（不捕获任何 CompressApp / Tkinter 对象），彻底杜绝退出时跨线程销毁 Tk 导致 SIGABRT。
    """

    def __init__(self, max_workers):
        self._max_workers = max(1, int(max_workers))
        self._queue = queue.Queue()
        self._workers = []
        self._lock = threading.Lock()
        self._shutdown = False
        self._cancel_pending = False

    def submit(self, fn, *args):
        task = _DaemonTask()
        with self._lock:
            if self._shutdown:
                raise RuntimeError("工作池已关闭，无法提交新任务")
            self._queue.put((task, fn, args))
            if len(self._workers) < self._max_workers:
                t = threading.Thread(target=self._worker_loop, daemon=True)
                self._workers.append(t)
                t.start()
        return task

    def _worker_loop(self):
        while True:
            item = self._queue.get()
            if item is None:
                return
            task, fn, args = item
            if self._cancel_pending or task._cancelled:
                task._finish(None)
                continue
            try:
                fn(*args)
                task._finish(None)
            except BaseException as exc:
                task._finish(exc)

    def shutdown(self, wait=False, cancel_futures=True):
        with self._lock:
            self._shutdown = True
            if cancel_futures:
                self._cancel_pending = True
                while True:
                    try:
                        item = self._queue.get_nowait()
                    except queue.Empty:
                        break
                    if item is not None:
                        item[0].cancel()
            workers = list(self._workers)
            for _ in workers:
                self._queue.put(None)
        if wait:
            for t in workers:
                try:
                    t.join()
                except Exception:
                    pass


def _write_temp_bytes_in_dir(temp_dir_path, data, prefix="tmp_"):
    """原子化将字节写入指定临时目录（纯函数，可在 Worker 线程安全调用）；
    采用 uuid + 'xb' 独占创建，避免 Windows 下 NamedTemporaryFile 在 ACL 异常目录触发 TMP_MAX 死循环，
    失败时立即清理残缺文件并安全回退至内存暂存。"""
    if not temp_dir_path:
        return None
    candidate_path = None
    try:
        for _ in range(8):
            candidate_path = os.path.join(temp_dir_path, f"{prefix}{uuid.uuid4().hex}.bin")
            try:
                with open(candidate_path, 'xb') as tf:
                    tf.write(data)
                return candidate_path
            except FileExistsError:
                candidate_path = None
                continue
        return None
    except Exception as e:
        print(f"写入临时文件失败，将回退至内存暂存: {e}")
        if candidate_path and os.path.exists(candidate_path):
            try:
                os.unlink(candidate_path)
            except Exception:
                pass
        return None


def _resolve_item_mime_pure(item, basename=None):
    """
    按严格优先级确定 Manifest MIME（纯函数，供提交与重命名预览共用）：
    1. 本次编码转换了格式，或重编码输出格式与原 Manifest MIME 不一致（误命名图片纠偏）：以实际输出格式 (_FORMAT_TO_MIME) 为准；
    2. 未转换格式且未发生 MIME 变更：优先保留原 Manifest 的 old_mime；
    3. 原 MIME 不存在：查 _MIME_MAP 再尝试 mimetypes.guess_type()；
    4. 仍无法判断：返回 None，绝不伪装成 image/jpeg。
    """
    actual_fmt = (item.get('actual_fmt') or '').upper()
    actual_mime = _FORMAT_TO_MIME.get(actual_fmt) if actual_fmt else None
    old_mime = item.get('old_mime')
    has_mime_mismatch = bool(
        item.get('mime_changed')
        or (actual_mime and old_mime and normalize_image_mime(actual_mime) != normalize_image_mime(old_mime))
    )
    if item.get('fmt_changed') or has_mime_mismatch:
        if actual_mime:
            return actual_mime
        return get_image_mime(basename or item.get('new_basename') or item.get('candidate_basename'))
    if old_mime:
        return old_mime
    return get_image_mime(basename or item.get('new_basename') or item.get('candidate_basename'))


def _resolve_rename_plan_pure(
    staged_renames,
    existing_ids,
    existing_bookpaths,
    session_deleted_bookpaths,
    has_addbookpath=True,
):
    """
    纯函数安全消解改名冲突（供 _resolve_staged_renames 与重命名预览共用，确保所见即所得）：
    禁止复用旧 ID 与历史已删路径，校验 MIME 兼容性及旧版 addfile 重名风险。
    返回: (staged_add_delete, staged_id_map, staged_href_map, staged_bookpath_map, updated_ids, updated_bookpaths)
    """
    work_ids = set(existing_ids)
    work_bps = set(existing_bookpaths)
    deleted_bps = set(session_deleted_bookpaths)

    staged_add_delete = []
    staged_id_map = {}
    staged_href_map = {}
    staged_bookpath_map = {}

    vacating_bp_to_mime = {}
    for item in staged_renames:
        old_bp_low = item['old_bookpath'].lower()
        vacating_bp_to_mime[old_bp_low] = normalize_image_mime(
            item.get('old_mime') or get_image_mime(item['old_bookpath'])
        )
        # 永不释放旧 ID（避免同 ID 先删后增）；仅对非本会话历史删除的旧路径预释放占位
        if old_bp_low not in deleted_bps:
            work_bps.discard(old_bp_low)

    # 旧版 Sigil 回退 addfile 时会统一写入默认目录，需按 basename 全局去重防跨子目录互相覆盖
    existing_basenames = set()
    if not has_addbookpath:
        for bp_low in work_bps:
            existing_basenames.add(posixpath.basename(bp_low))

    for item in staged_renames:
        name_part = item['name_part']
        new_ext = item['new_ext']
        old_bookpath_dir = item['old_bookpath_dir']
        old_href_dir = item['old_href_dir']

        clean_stem = re.sub(r'[^\w\-]', '_', name_part)
        base_new_id = f"img_{clean_stem}_{new_ext}" if new_ext else f"img_{clean_stem}"
        new_id = base_new_id
        id_counter = 1
        while new_id in work_ids:
            new_id = f"{base_new_id}_{id_counter}"
            id_counter += 1
        work_ids.add(new_id)

        new_basename = item['candidate_basename']
        new_bookpath = item['candidate_bookpath']
        new_href = item['candidate_href']
        target_mime = normalize_image_mime(_resolve_item_mime_pure(item, new_basename))
        href_counter = 1

        def _is_path_blocked(bp_low, base_low, expected_mime=target_mime):
            if bp_low in work_bps or bp_low in deleted_bps:
                return True
            # 若命中待释放旧路径但 MIME 不兼容，禁止复用（否则会退化为同路径先删后增导致丢图）
            if bp_low in vacating_bp_to_mime and vacating_bp_to_mime[bp_low] != expected_mime:
                return True
            if not has_addbookpath and base_low in existing_basenames:
                return True
            return False

        while _is_path_blocked(new_bookpath.lower(), new_basename.lower()):
            new_basename = f"{name_part}_{href_counter}.{new_ext}" if new_ext else f"{name_part}_{href_counter}"
            new_bookpath = normalize_bookpath(posixpath.join(old_bookpath_dir, new_basename)) if old_bookpath_dir else new_basename
            new_href = normalize_bookpath(posixpath.join(old_href_dir, new_basename)) if old_href_dir else new_basename
            href_counter += 1

        work_bps.add(new_bookpath.lower())
        if not has_addbookpath:
            existing_basenames.add(new_basename.lower())

        staged_id_map[item['id']] = new_id
        staged_href_map[item['old_href']] = new_href
        staged_bookpath_map[item['old_bookpath']] = new_bookpath
        staged_add_delete.append({
            'id': item['id'],
            'old_href': item['old_href'],
            'old_bookpath': item['old_bookpath'],
            'old_mime': item.get('old_mime'),
            'fmt_changed': item.get('fmt_changed', False),
            'mime_changed': item.get('mime_changed', False),
            'actual_fmt': item.get('actual_fmt'),
            'new_id': new_id,
            'new_basename': new_basename,
            'new_bookpath': new_bookpath,
            'properties': item.get('properties'),
            'fallback': item.get('fallback'),
            'overlay': item.get('overlay'),
            'temp_path': item.get('temp_path'),
            'data': item.get('data'),
            'had_conflict': (href_counter > 1),
        })

    return staged_add_delete, staged_id_map, staged_href_map, staged_bookpath_map, work_ids, work_bps


def _compute_rename_stems_pure(all_images, selected_imgs, cover_info, html_contents, cancel_event=None, rename_prefix='p'):
    """纯函数实现：按 Spine 阅读顺序统计图片调用链并计算新文件名（不引用任何 GUI / Tk 对象）"""
    prefix = _sanitize_rename_prefix(rename_prefix)
    cover_hrefs, cover_ids, cover_html_hrefs, cover_html_ids = cover_info

    rename_candidates = [
        img for img in selected_imgs
        if img['id'] not in cover_ids and normalize_bookpath(img['href']) not in cover_hrefs
    ]
    href_to_imgid = {normalize_bookpath(img['href']): img['id'] for img in rename_candidates}
    bookpath_to_imgid = {normalize_bookpath(img.get('bookpath', img['href'])): img['id'] for img in rename_candidates}
    href_to_imgid_lower = {}
    for k, v in href_to_imgid.items():
        kl = k.lower()
        href_to_imgid_lower[kl] = None if kl in href_to_imgid_lower else v
    bookpath_to_imgid_lower = {}
    for k, v in bookpath_to_imgid.items():
        kl = k.lower()
        bookpath_to_imgid_lower[kl] = None if kl in bookpath_to_imgid_lower else v
    img_call_positions = {img['id']: [] for img in rename_candidates}
    call_counter = 0

    for html_id, html_href, html_text, _ in html_contents:
        if cancel_event is not None and cancel_event.is_set():
            return None
        if html_id in cover_html_ids or html_href in cover_html_hrefs:
            continue

        try:
            for tok_kind, tok_start, tok_end, tok_extra in iter_html_tokens(html_text):
                if cancel_event is not None and cancel_event.is_set():
                    return None
                tag_urls = []
                if tok_kind == 'style':
                    body_start, body_end = tok_extra
                    style_body = html_text[body_start:body_end]
                    allow_entities = '<![CDATA[' not in style_body
                    for u in extract_css_urls(style_body, allow_xml_entities=allow_entities):
                        tag_urls.append((u, True, allow_entities))
                elif tok_kind == 'tag':
                    tag_text = html_text[tok_start:tok_end]
                    is_media_tag = bool(_RE_MEDIA_TAG_NAME.match(tag_text))

                    for attr_name, attr_val, _, _, _ in iter_tag_attributes(tag_text):
                        if not attr_val:
                            continue
                        attr_low = attr_name.lower()
                        if is_media_tag:
                            if _RE_IMG_REF_ATTR_NAME.match(attr_name):
                                tag_urls.append((attr_val, False, True))
                            elif attr_low == 'srcset':
                                for cand_url, _ in parse_srcset_candidates(attr_val):
                                    if cand_url:
                                        tag_urls.append((cand_url, False, True))
                        if attr_low == 'style' or attr_low in _SVG_URL_ATTR_NAMES:
                            for u in extract_css_urls(attr_val, allow_xml_entities=True):
                                tag_urls.append((u, True, True))
                else:
                    continue

                matched_ids_in_tag = []
                for raw_url, is_css_url, allow_xml_ent in tag_urls:
                    is_root_abs = raw_url.strip().startswith('/')
                    norm_path, _ = normalize_epub_path(html_href, raw_url, is_css=is_css_url, allow_xml_entities=allow_xml_ent)
                    if not norm_path:
                        continue
                    if is_root_abs:
                        matched_img_id = (
                            bookpath_to_imgid.get(norm_path)
                            or href_to_imgid.get(norm_path)
                            or bookpath_to_imgid_lower.get(norm_path.lower())
                            or href_to_imgid_lower.get(norm_path.lower())
                        )
                    else:
                        matched_img_id = href_to_imgid.get(norm_path) or href_to_imgid_lower.get(norm_path.lower())
                        if not matched_img_id and norm_path.startswith('../'):
                            trimmed = norm_path
                            while trimmed.startswith('../'):
                                trimmed = trimmed[3:]
                            matched_img_id = href_to_imgid.get(trimmed) or href_to_imgid_lower.get(trimmed.lower())
                    if matched_img_id and matched_img_id in img_call_positions and matched_img_id not in cover_ids:
                        if matched_img_id not in matched_ids_in_tag:
                            matched_ids_in_tag.append(matched_img_id)

                for matched_img_id in matched_ids_in_tag:
                    call_counter += 1
                    if call_counter not in img_call_positions[matched_img_id]:
                        img_call_positions[matched_img_id].append(call_counter)

        except Exception as e:
            raise RuntimeError(f"解析文件 '{html_href}' (ID: {html_id}) 的图片引用失败，禁止使用部分扫描结果: {e}") from e

    digits = max(3, len(str(call_counter)))
    fmt_str = f"{prefix}{{:0{digits}d}}"

    final_stems = {}
    for img in selected_imgs:
        img_id = img['id']
        img_href = normalize_bookpath(img['href'])

        if img_id in cover_ids or img_href in cover_hrefs:
            continue

        positions = img_call_positions.get(img_id, [])
        if not positions:
            continue

        stem_parts = [fmt_str.format(pos) for pos in positions[:3]]
        final_stems[img_id] = "_".join(stem_parts) + ("__" if len(positions) > 3 else "")

    return final_stems


def _worker_async_prepare(all_images, selected_imgs, cover_info, html_contents, prep_q, cancel_event, rename_prefix='p'):
    """纯函数后台准备 Worker（绝不持有 CompressApp / Tk 引用，杜绝跨线程释放 Tk 引发 SIGABRT）"""
    if cancel_event is not None and cancel_event.is_set():
        return
    try:
        stems = _compute_rename_stems_pure(
            all_images, selected_imgs, cover_info, html_contents,
            cancel_event=cancel_event, rename_prefix=rename_prefix
        )
        if stems is None:
            return
        if cancel_event is None or not cancel_event.is_set():
            prep_q.put((True, stems))
    except Exception as e:
        err_msg = f"计算重命名索引异常: {e}\n{traceback.format_exc()}"
        print(err_msg)
        if cancel_event is None or not cancel_event.is_set():
            prep_q.put((False, err_msg))


def _worker_process_single_image(img_info, opts, raw_data, result_q, cancel_event, temp_dir_path=None):
    """纯函数单图编码 Worker（直接落盘至临时目录避免阻塞 GUI 主线程，且绝不持有 Tk 引用）"""
    if cancel_event is not None and cancel_event.is_set():
        return

    orig_len = len(raw_data)
    img_id = img_info['id']
    try:
        img_warnings = []
        new_data, target_fmt, status = encode_single_image(img_info, opts, raw_data, warnings_out=img_warnings)
        if cancel_event is None or not cancel_event.is_set():
            new_len = len(new_data) if new_data is not None else orig_len
            temp_path = None
            if new_data is not None and temp_dir_path:
                temp_path = _write_temp_bytes_in_dir(temp_dir_path, new_data, prefix="wrk_")
                if temp_path is not None:
                    new_data = None
            result_q.put((True, img_id, new_data, target_fmt, orig_len, status, img_warnings, temp_path, new_len))
    except UnidentifiedImageError:
        if cancel_event is None or not cancel_event.is_set():
            result_q.put((False, img_id, "无法识别的图像格式或图片文件已损坏 (UnidentifiedImageError)", None, orig_len, 'error'))
    except MemoryError:
        if cancel_event is None or not cancel_event.is_set():
            result_q.put((False, img_id, "图像处理失败：内存不足 (MemoryError)", None, orig_len, 'error'))
    except OSError as os_err:
        if cancel_event is None or not cancel_event.is_set():
            result_q.put((False, img_id, f"图像解码/读取失败，数据可能损坏或不完整: {os_err}", None, orig_len, 'error'))
    except ValueError as val_err:
        if cancel_event is None or not cancel_event.is_set():
            result_q.put((False, img_id, f"图像参数校验失败: {val_err}", None, orig_len, 'error'))
    except Exception as e:
        if cancel_event is None or not cancel_event.is_set():
            result_q.put((False, img_id, f"未知处理异常: {e}\n{traceback.format_exc()}", None, orig_len, 'error'))


def _worker_preview_compare(img_info_snap, opts, raw_data, cmp_q):
    """纯函数预览试压 Worker（不捕获任何 Tk / 窗口闭包引用）"""
    try:
        img_warnings = []
        new_data, target_fmt, status = encode_single_image(img_info_snap, opts, raw_data, warnings_out=img_warnings)
        if new_data is None:
            cmp_q.put((True, (None, 0, target_fmt, status, img_warnings)))
            return
        with Image.open(BytesIO(new_data)) as cmp_raw:
            cmp_icc = cmp_raw.info.get('icc_profile')
            cmp_copy = cmp_raw.copy()
            was_cmp_cmyk = (cmp_copy.mode == 'CMYK')
            if was_cmp_cmyk and cmp_icc and 'icc_profile' not in cmp_copy.info:
                cmp_copy.info['icc_profile'] = cmp_icc
            cmp_img = convert_cmyk_to_rgb(cmp_copy)
            if cmp_img.mode == 'LAB':
                cmp_img = convert_lab_to_rgb(cmp_img)
            if cmp_icc and not was_cmp_cmyk:
                baked_cmp, ok_cmp = convert_icc_to_srgb(cmp_img, cmp_icc)
                if ok_cmp:
                    cmp_img = baked_cmp
            if cmp_img.mode in _HIGH_BIT_GRAY_MODES:
                cmp_img = _downscale_high_bit_gray_to_l(cmp_img)
            cmp_img.load()
        cmp_q.put((True, (cmp_img, len(new_data), target_fmt, status, img_warnings)))
    except Exception as cmp_err:
        cmp_q.put((False, cmp_err))


def _worker_load_preview_base(raw_data, load_q):
    """纯函数预览原图异步解码 Worker（在后台完成解码/EXIF/CMYK/ICC 烘焙，绝不阻塞 GUI 主线程）"""
    try:
        with Image.open(BytesIO(raw_data)) as orig_img:
            pw_raw, ph_raw = orig_img.size
            if pw_raw * ph_raw > MAX_PIXELS:
                raise ValueError(f"图片尺寸超出预览安全上限 ({pw_raw}×{ph_raw} > {MAX_PIXELS} 像素)")
            orig_icc = orig_img.info.get('icc_profile')
            unrotated = ImageOps.exif_transpose(orig_img)
            if unrotated is orig_img:
                unrotated = orig_img.copy()
            was_orig_cmyk = (unrotated.mode == 'CMYK')
            if was_orig_cmyk and orig_icc and 'icc_profile' not in unrotated.info:
                unrotated.info['icc_profile'] = orig_icc
            unrotated = convert_cmyk_to_rgb(unrotated)
            if unrotated.mode == 'LAB':
                unrotated = convert_lab_to_rgb(unrotated)
            if orig_icc and not was_orig_cmyk:
                baked_preview, ok_preview = convert_icc_to_srgb(unrotated, orig_icc)
                if ok_preview:
                    unrotated = baked_preview
            if unrotated.mode in _HIGH_BIT_GRAY_MODES:
                unrotated = _downscale_high_bit_gray_to_l(unrotated)
            unrotated.load()
        load_q.put((True, unrotated))
    except Exception as load_err:
        load_q.put((False, load_err))


def _worker_rename_preview(
    sel_snap,
    cover_info,
    html_contents,
    css_contents,
    prefix,
    opts,
    existing_ids,
    existing_bookpaths,
    session_deleted_bookpaths,
    has_addbookpath,
    plan_q,
):
    """纯函数重命名预览 Worker（与实际提交共用 _resolve_rename_plan_pure 冲突消解逻辑，所见即所得）"""
    try:
        stems = _compute_rename_stems_pure(None, sel_snap, cover_info, html_contents, rename_prefix=prefix) or {}
        css_ref_hrefs = set()
        for _cid, chref, ctext, _ in css_contents:
            if not ctext:
                continue
            for u in extract_css_urls(ctext, allow_xml_entities=False):
                np, _ = normalize_epub_path(chref, u, is_css=True, allow_xml_entities=False)
                if np:
                    css_ref_hrefs.add(np.lower())

        cover_hrefs, cover_ids, _, _ = cover_info
        do_conv = bool(opts.get('do_conv'))
        conv_target = (opts.get('conv_target') or '').upper()
        if conv_target == 'JPG':
            conv_target = 'JPEG'

        staged_preview = []
        for im in sel_snap:
            img_id = im['id']
            old_href = normalize_bookpath(im['href'])
            old_bp = normalize_bookpath(im.get('bookpath') or old_href)
            if img_id in cover_ids or old_href in cover_hrefs:
                continue
            if img_id not in stems:
                continue
            old_basename = posixpath.basename(old_bp)
            old_bp_dir = posixpath.dirname(old_bp)
            old_href_dir = posixpath.dirname(old_href)
            old_raw_ext = old_basename.rsplit('.', 1)[-1] if '.' in old_basename else ''
            old_ext = old_raw_ext.upper() if old_raw_ext else ''
            if old_ext == 'JPG':
                old_ext = 'JPEG'
            is_anim = bool(im.get('is_animated'))
            fmt_changed = bool(do_conv and conv_target and not is_anim and (conv_target != old_ext or not old_ext))
            new_ext = ('jpg' if conv_target == 'JPEG' else conv_target.lower()) if fmt_changed else old_raw_ext
            name_part = stems[img_id]
            cand_base = f"{name_part}.{new_ext}" if new_ext else name_part
            cand_bp = normalize_bookpath(posixpath.join(old_bp_dir, cand_base)) if old_bp_dir else cand_base
            cand_href = normalize_bookpath(posixpath.join(old_href_dir, cand_base)) if old_href_dir else cand_base
            if cand_bp != old_bp or fmt_changed:
                staged_preview.append({
                    'id': img_id,
                    'old_href': old_href,
                    'old_bookpath': old_bp,
                    'old_href_dir': old_href_dir,
                    'old_bookpath_dir': old_bp_dir,
                    'old_mime': im.get('mime') or get_image_mime(old_basename),
                    'fmt_changed': fmt_changed,
                    'mime_changed': fmt_changed,
                    'actual_fmt': conv_target if fmt_changed else None,
                    'name_part': name_part,
                    'new_ext': new_ext,
                    'candidate_basename': cand_base,
                    'candidate_bookpath': cand_bp,
                    'candidate_href': cand_href,
                })

        resolved_list, _, _, _, _, _ = _resolve_rename_plan_pure(
            staged_preview,
            existing_ids,
            existing_bookpaths,
            session_deleted_bookpaths,
            has_addbookpath=has_addbookpath,
        )
        resolved_by_id = {it['id']: it for it in resolved_list}
        plan_q.put((True, (stems, css_ref_hrefs, resolved_by_id)))
    except Exception as exc:
        plan_q.put((False, str(exc)))


def check_dependencies():
    """检查依赖库 Pillow 是否符合运行条件"""
    if PIL is None or Image is None:
        return "Pillow 库未安装或加载异常"

    ver_str = getattr(PIL, '__version__', '')
    ver_tuple = _get_pillow_version_tuple()
    if ver_tuple < (8, 0, 0):
        return f"Pillow 版本过低 (当前 {ver_str}，需 >= 8.0.0)"
    return None


class CompressApp:
    def __init__(self, root, bk):
        self.root = root
        self.bk = bk
        self.images = []
        self.error_details = []
        self._ui_disabled = False
        self._is_processing = False
        self._is_cancelled = False
        self._modal_pause = False
        self._run_id = 0
        self.inflight_mem_bytes = 0
        self.active_futures = {}
        self.process_queue = deque()
        self._run_cancel_event = None
        self.fatal_error = False
        self.discard_changes = False
        self.has_modified = False
        self.temp_dir = None
        self.executor = None

        self._check_queue_job = None
        self._scroll_job = None
        self._resize_job = None
        self._tree_resize_job = None
        self._search_job = None
        self._init_load_job = None
        self._is_loading_images = False
        self._init_pending_items = None
        self._init_cover_info = None
        self._is_stopping = False
        self._run_temp_dir_path = None
        self._commit_wrote_bk = False
        self._right_content_height = 0
        self._name_counts = {}
        self._cached_cover_cnt = 0
        self._cached_anim_cnt = 0
        self._cached_trans_cnt = 0
        self._cache_images_sig = None
        self._search_trace_id = None
        self._preview_win = None
        self._preview_controller = None
        self._var_preview_zoom = None
        self._rename_preview_win = None
        self._rename_preview_closer = None
        self._batch_stopped = False

        self._existing_ids = set()
        self._existing_bookpaths = set()
        self._session_deleted_ids = set()
        self._session_deleted_bookpaths = set()
        self._cached_html_contents = None
        self._cached_css_contents = None
        self._sort_col = None
        self._sort_order = None  # None | 'desc' | 'asc'
        self._size_sort_order = None  # 兼容旧属性：与 Size 排序状态同步

        self.prefs = self.load_prefs()

        self.is_dark = False
        if self.bk is not None and hasattr(self.bk, 'colorMode'):
            try:
                self.is_dark = (str(self.bk.colorMode()).lower() == 'dark')
            except Exception:
                pass

        if self.is_dark:
            self.theme = {
                'bg': '#1e1f22',
                'surface': '#2b2d30',
                'stripe_even': '#26282b',
                'stripe_odd': '#2b2d30',
                'fg': '#dfe1e5',
                'fg_muted': '#9da0a8',
                'label_fg': '#c8ccd4',
                'border': '#3c3f41',
                'accent': '#3574f0',
                'accent_active': '#2b60c9',
                'panel_active': '#589df6',
                'panel_inactive': '#bbbbbb',
                'btn_bg': '#35373b',
                'btn_active': '#43464b',
                'btn_disabled_bg': '#2b2d30',
                'btn_disabled_fg': '#6f737a',
                'heading_bg': '#313338',
                'cancel_bg': '#4a2325',
                'cancel_fg': '#f28b82',
                'cancel_active': '#5f2c2f',
                'text_bg': '#252629',
                'text_fg': '#dfe1e5',
                'input_bg': '#2b2d30',
                'strike_fg': '#7a7e85',
            }
        else:
            self.theme = {
                'bg': '#f4f6f9',
                'surface': '#ffffff',
                'stripe_even': '#fafbfc',
                'stripe_odd': '#ffffff',
                'fg': '#2c3e50',
                'fg_muted': '#555555',
                'label_fg': '#34495e',
                'border': '#dcdde1',
                'accent': '#3498db',
                'accent_active': '#2980b9',
                'panel_active': '#2980b9',
                'panel_inactive': '#34495e',
                'btn_bg': '#e0e6ed',
                'btn_active': '#d1d8e0',
                'btn_disabled_bg': '#e0e6ed',
                'btn_disabled_fg': '#95a5a6',
                'heading_bg': '#e0e6ed',
                'cancel_bg': '#fdecea',
                'cancel_fg': '#c0392b',
                'cancel_active': '#fadbd8',
                'text_bg': '#fafafa',
                'text_fg': '#2c3e50',
                'input_bg': '#ffffff',
                'strike_fg': '#888888',
            }

        self.root.title(f"CompressImg-Pro V{_get_plugin_version()}")
        try:
            self.dpi_scale = max(1.0, min(2.5, float(self.root.winfo_fpixels('1i')) / 96.0))
        except Exception:
            self.dpi_scale = 1.0
        sw = max(800, self.root.winfo_screenwidth() or 1280)
        sh = max(600, self.root.winfo_screenheight() or 800)
        work_x, work_y, work_w, work_h = 0, 0, sw, sh
        if sys.platform == 'win32':
            try:
                import ctypes
                class _RECT(ctypes.Structure):
                    _fields_ = [('left', ctypes.c_long), ('top', ctypes.c_long), ('right', ctypes.c_long), ('bottom', ctypes.c_long)]
                rc = _RECT()
                if ctypes.windll.user32.SystemParametersInfoW(0x0030, 0, ctypes.byref(rc), 0):
                    rw = rc.right - rc.left
                    rh = rc.bottom - rc.top
                    if rw >= 640 and rh >= 480:
                        work_x, work_y, work_w, work_h = int(rc.left), int(rc.top), int(rw), int(rh)
            except Exception:
                pass
        init_w = min(self._sc(1240), max(760, work_w - 80))
        init_h = min(self._sc(820), max(560, work_h - 80))
        min_w = min(self._sc(980), max(720, work_w - 60))
        min_h = min(self._sc(620), max(500, work_h - 60))
        init_x = work_x + max(0, (work_w - init_w) // 2)
        init_y = work_y + max(0, (work_h - init_h) // 2)
        self.root.geometry(f"{init_w}x{init_h}+{init_x}+{init_y}")
        self.root.minsize(min_w, min_h)

        self.style = ttk.Style()
        if 'clam' in self.style.theme_names():
            self.style.theme_use('clam')

        self.os_font = "微软雅黑" if sys.platform == "win32" else ("Helvetica Neue" if sys.platform == "darwin" else "sans-serif")

        t = self.theme
        self.bg_color = t['bg']

        self._panels = {}
        raw_states = self.prefs.get('panel_states', {})
        self.panel_states = self._normalize_panel_states(raw_states)
        self.root.configure(background=t['bg'])

        self.style.configure(".", font=(self.os_font, 10), background=t['bg'], foreground=t['fg'])
        self.style.configure("TCheckbutton", focuscolor=t['bg'], background=t['bg'], foreground=t['fg'])
        self.style.configure("TRadiobutton", focuscolor=t['bg'], background=t['bg'], foreground=t['fg'])
        self.style.map("TRadiobutton", foreground=[('disabled', t['fg_muted'])], background=[('active', t['bg'])])
        self.style.map("TCheckbutton", foreground=[('disabled', t['fg_muted'])], background=[('active', t['bg'])])

        self.style.configure("TCombobox", foreground=t['fg'], fieldbackground=t['input_bg'], background=t['btn_bg'])
        self.style.map(
            'TCombobox',
            fieldbackground=[('readonly', t['input_bg']), ('disabled', t['input_bg']), ('!disabled', t['input_bg'])],
            selectbackground=[('focus', t['accent']), ('!focus', t['input_bg'])],
            selectforeground=[('focus', 'white'), ('!focus', t['fg'])],
            foreground=[('disabled', t['fg_muted']), ('!disabled', t['fg'])]
        )
        self.style.configure("TSpinbox", foreground=t['fg'], fieldbackground=t['input_bg'], background=t['btn_bg'])
        self.style.map(
            'TSpinbox',
            fieldbackground=[('readonly', t['input_bg']), ('disabled', t['input_bg']), ('!disabled', t['input_bg'])],
            selectbackground=[('focus', t['accent']), ('!focus', t['input_bg'])],
            selectforeground=[('focus', 'white'), ('!focus', t['fg'])],
            foreground=[('disabled', t['fg_muted']), ('!disabled', t['fg'])]
        )

        self.style.configure("TFrame", background=t['bg'])
        self.style.configure("TLabelframe", background=t['bg'], borderwidth=1, bordercolor=t['border'])
        self.style.configure("TLabelframe.Label", font=(self.os_font, 11, "bold"), foreground=t['label_fg'], background=t['bg'])

        self.style.configure("TButton", font=(self.os_font, 10), padding=6, relief="flat", background=t['btn_bg'], foreground=t['fg'])
        self.style.map("TButton", background=[('active', t['btn_active']), ('disabled', t['btn_disabled_bg'])], foreground=[('disabled', t['btn_disabled_fg'])])
        self.style.configure("Compact.TButton", font=(self.os_font, 9), padding=(8, 0), relief="flat", background=t['btn_bg'], foreground=t['fg'])
        self.style.map("Compact.TButton", background=[('active', t['btn_active']), ('disabled', t['btn_disabled_bg'])], foreground=[('disabled', t['btn_disabled_fg'])])

        self.style.configure("Accent.TButton", font=(self.os_font, 10, "bold"), padding=6, relief="flat", background=t['accent'], foreground="white")
        self.style.map(
            "Accent.TButton",
            background=[('active', t['accent_active']), ('disabled', t['btn_disabled_bg'])],
            foreground=[('disabled', t['btn_disabled_fg'])]
        )

        processing_color = "#154360"
        processing_hover = "#b45309" if not self.is_dark else "#9a3412"
        self.style.configure("Processing.TButton", font=(self.os_font, 10, "bold"), padding=6, relief="flat", background=processing_color, foreground="white")
        self.style.map(
            "Processing.TButton",
            background=[('active', processing_hover), ('disabled', processing_color)],
            foreground=[('active', 'white'), ('disabled', 'white')]
        )

        error_color = "#e74c3c"
        self.style.configure("Error.TButton", font=(self.os_font, 10, "bold"), padding=6, relief="flat", background=error_color, foreground="white")
        self.style.map("Error.TButton", background=[('disabled', error_color)], foreground=[('disabled', 'white')])

        self.style.configure("Cancel.TButton", font=(self.os_font, 10), padding=6, relief="flat", background=t['cancel_bg'], foreground=t['cancel_fg'])
        self.style.map(
            "Cancel.TButton",
            background=[('active', t['cancel_active']), ('disabled', t['btn_disabled_bg'])],
            foreground=[('disabled', t['btn_disabled_fg'])]
        )

        self.style.configure("Treeview", rowheight=self._sc(28), borderwidth=0, background=t['surface'], fieldbackground=t['surface'], foreground=t['fg'], font=(self.os_font, 10))
        self.style.configure("Treeview.Heading", font=(self.os_font, 10, "bold"), background=t['heading_bg'], foreground=t['fg'], relief="flat", padding=5)
        self.style.map('Treeview', background=[('selected', t['accent'])], foreground=[('selected', 'white')])
        self.style.map('Treeview.Heading', background=[('active', t['btn_active'])])

        self.build_ui()
        self._start_init_load()
        atexit.register(self._cleanup_temp_dir)

    def _sc(self, px):
        """按当前显示器 DPI 缩放像素尺寸"""
        return max(1, int(round(px * getattr(self, 'dpi_scale', 1.0))))

    def _close_auxiliary_windows(self):
        """关闭非模态预览窗与重命名预览窗，防止批处理或退出时残留悬空句柄"""
        ctrl = getattr(self, '_preview_controller', None)
        if ctrl is not None and callable(ctrl.get('close')):
            try:
                ctrl['close']()
            except Exception:
                pass
        self._preview_controller = None
        self._preview_win = None

        rcloser = getattr(self, '_rename_preview_closer', None)
        if callable(rcloser):
            try:
                rcloser()
            except Exception:
                pass
        self._rename_preview_closer = None
        rwin = getattr(self, '_rename_preview_win', None)
        if rwin is not None:
            try:
                if rwin.winfo_exists():
                    rwin.destroy()
            except Exception:
                pass
            self._rename_preview_win = None

    def close_app(self, from_window_close=False):
        """关闭程序时释放资源并清除异步调度任务（若处理中关闭则强制丢弃未完成修改，防止部分提交）"""
        if from_window_close and self._is_processing:
            self._modal_pause = True
            try:
                confirm = messagebox.askyesno(
                    "处理正在进行中",
                    "图片批处理尚未完成，此时关闭窗口将中止任务并放弃本次插件会话中的全部修改，以防止电子书出现部分提交。\n\n确定要中止并退出吗？",
                    parent=self.root
                )
            finally:
                self._modal_pause = False
            if not confirm:
                return
            self.discard_changes = True
        elif self._is_processing:
            self.discard_changes = True

        self._is_cancelled = True
        self._is_processing = False
        if getattr(self, '_run_cancel_event', None) is not None:
            self._run_cancel_event.set()
        self._close_auxiliary_windows()
        try:
            atexit.unregister(self._cleanup_temp_dir)
        except Exception:
            pass

        for job_attr in ('_check_queue_job', '_scroll_job', '_resize_job', '_tree_resize_job', '_search_job', '_init_load_job'):
            job_id = getattr(self, job_attr, None)
            if job_id and self.root:
                try:
                    self.root.after_cancel(job_id)
                except Exception:
                    pass
                setattr(self, job_attr, None)
        self._init_pending_items = None
        self._is_loading_images = False

        if self.executor:
            try:
                self.executor.shutdown(wait=False, cancel_futures=True)
            except TypeError:
                self.executor.shutdown(wait=False)
            except Exception:
                pass
            self.executor = None

        if isinstance(getattr(self, 'active_futures', None), dict):
            self.active_futures.clear()
        if hasattr(self, 'process_queue') and self.process_queue is not None:
            self.process_queue.clear()
        self.inflight_mem_bytes = 0

        if getattr(self, '_search_trace_id', None) and getattr(self, 'var_search', None) is not None:
            try:
                self.var_search.trace_remove('write', self._search_trace_id)
            except Exception:
                pass
            self._search_trace_id = None

        self._cleanup_temp_dir()
        self.save_prefs()

        try:
            self.root.destroy()
        except Exception:
            pass

    @staticmethod
    def _normalize_panel_states(raw_states):
        """规范化面板展开状态，确保首次启动默认折叠且互斥模式不会同时开启"""
        if not isinstance(raw_states, dict):
            raw_states = {}
        states = {
            'panel_conv': bool(raw_states.get('panel_conv', False)),
            'panel_qlty': bool(raw_states.get('panel_qlty', False)),
            'panel_scale': bool(raw_states.get('panel_scale', False)),
            'panel_adv': bool(raw_states.get('panel_adv', False)),
            'panel_meta': bool(raw_states.get('panel_meta', False)),
        }
        # 互斥约束：格式转化 vs 质量压缩 vs 高级无损压缩（图片缩放与隐私清理可自由组合）
        if states['panel_conv']:
            states['panel_qlty'] = False
            states['panel_adv'] = False
        elif states['panel_qlty']:
            states['panel_adv'] = False
        return states

    def _is_panel_open(self, key):
        return bool(self.panel_states.get(key, False))

    def cancel_all_changes(self):
        """放弃本次插件会话中的全部修改并退出（返回非 0 交由 Sigil 自动丢弃变更）"""
        if self._is_processing:
            self.close_app(from_window_close=True)
            return
        if self.has_modified or self._ui_disabled:
            self._modal_pause = True
            try:
                confirm = messagebox.askyesno(
                    "取消全部修改",
                    "确定要放弃本次打开插件以来的全部修改并退出吗？\n\n退出后 Sigil 将自动丢弃所有变更，原电子书保持不变。",
                    parent=self.root
                )
            finally:
                self._modal_pause = False
            if not confirm:
                return
        self.discard_changes = True
        self.close_app()

    def load_prefs(self):
        """
        读取插件配置并处理旧版插件目录本地 JSON 到 Sigil JSONPrefs 的首次迁移：
        1. 优先读取 Sigil JSONPrefs；
        2. 若 JSONPrefs 为空且存在旧本地 JSON，自动迁移并立即通过 bk.savePrefs() 持久化；
        3. 若 JSONPrefs 非空但尚未标记已迁移，仅用旧本地 JSON 补齐缺失键（不覆盖新配置）。
        """
        self._bk_prefs = None
        legacy_path = os.path.join(str(_PLUGIN_DIR), ".sigil_compress_plugin_prefs.json")
        legacy_data = None
        if os.path.exists(legacy_path):
            try:
                with open(legacy_path, encoding='utf-8') as f:
                    parsed = json.load(f)
                    if isinstance(parsed, dict):
                        legacy_data = parsed
            except Exception as e:
                print(f"读取旧版配置文件失败: {e}")

        if self.bk is not None and hasattr(self.bk, 'getPrefs'):
            try:
                bk_prefs = self.bk.getPrefs()
                if isinstance(bk_prefs, dict):
                    self._bk_prefs = bk_prefs
                    if legacy_data and not bk_prefs.get('_migrated_from_local'):
                        prev_snapshot = dict(bk_prefs)
                        merged_view = dict(legacy_data)
                        merged_view.update(prev_snapshot)
                        bk_prefs.clear()
                        bk_prefs.update(merged_view)
                        bk_prefs['_migrated_from_local'] = True
                        if hasattr(self.bk, 'savePrefs'):
                            try:
                                self.bk.savePrefs(bk_prefs)
                            except Exception as mig_err:
                                # 迁移提交失败时清除迁移标记并恢复原对象状态，确保下次启动可重新迁移
                                bk_prefs.clear()
                                bk_prefs.update(prev_snapshot)
                                print(f"迁移旧配置至 Sigil JSONPrefs 失败，下次启动将重试: {mig_err}")
                                return merged_view
                    if bk_prefs:
                        return dict(bk_prefs)
            except Exception as e:
                print(f"通过 Sigil API 读取配置失败，将回退本地文件: {e}")

        return dict(legacy_data) if legacy_data else {}

    def save_prefs(self):
        """优先通过 Sigil 官方 API (JSONPrefs) 保存配置，失败时回退至插件目录本地文件"""
        if not hasattr(self, 'combo_conv'):
            return
        path = os.path.join(str(_PLUGIN_DIR), ".sigil_compress_plugin_prefs.json")

        def _to_int(val, default):
            try:
                if isinstance(val, str):
                    val = val.replace("级", "").strip()
                return int(val)
            except Exception:
                return default

        prefs = {
            'combo_conv': self.combo_conv.get(),
            'conv_type': self.var_conv_type.get(),
            'conv_lossless_lvl': f"{_to_int(self.combo_conv_lossless_level.get(), 2)}级",
            'conv_qlty': _to_int(self.sp_conv_qlty.get(), 80),
            'conv_keep_smaller': self.var_conv_keep_smaller.get(),
            'conv_auto_grayscale': self.var_conv_auto_grayscale.get(),
            'conv_progressive_jpeg': self.var_conv_progressive_jpeg.get(),
            'jpeg_qlty': _to_int(self.sp_jpeg_qlty.get(), 80),
            'webp_qlty': _to_int(self.sp_webp_qlty.get(), 80),
            'keep_smaller': self.var_keep_smaller.get(),
            'auto_grayscale': self.var_auto_grayscale.get(),
            'progressive_jpeg': self.var_progressive_jpeg.get(),
            'scale_type': self.var_scale_type.get(),
            'scale_percent': _to_int(self.sp_scale_percent.get(), 50),
            'scale_width': _to_int(self.sp_scale_width.get(), 800),
            'scale_height': _to_int(self.sp_scale_height.get(), 800),
            'scale_max_edge': _to_int(self.sp_scale_max_edge.get(), 1600),
            'no_upscale': self.var_no_upscale.get(),
            'depth_cmp': self.var_colordepth_cmp.get(),
            'lossless_lvl': f"{_to_int(self.combo_adv_lossless.get(), 2)}级",
            'strip_meta': self.var_strip_meta.get(),
            'batch_rename': self.var_batch_rename.get(),
            'rename_prefix': _sanitize_rename_prefix(self.var_rename_prefix.get()),
            'filter_small': self.var_filter_small.get(),
            'small_threshold_kb': max(0, _to_int(self.sp_small_kb.get(), 50)),
            'protect_cover': self.var_protect_cover.get(),
            'protect_transparent': self.var_protect_transparent.get(),
            'panel_states': dict(getattr(self, 'panel_states', {}))
        }
        saved_via_bk = False
        if self.bk is not None and hasattr(self.bk, 'savePrefs'):
            try:
                bk_prefs = getattr(self, '_bk_prefs', None)
                if bk_prefs is None and hasattr(self.bk, 'getPrefs'):
                    bk_prefs = self.bk.getPrefs()
                if isinstance(bk_prefs, dict):
                    bk_prefs.update(prefs)
                    self.bk.savePrefs(bk_prefs)
                    self._bk_prefs = bk_prefs
                else:
                    self.bk.savePrefs(prefs)
                saved_via_bk = True
            except Exception as e:
                print(f"通过 Sigil API 保存配置失败，将回退本地文件: {e}")

        if not saved_via_bk:
            try:
                with open(path, 'w', encoding='utf-8') as f:
                    json.dump(prefs, f, ensure_ascii=False, indent=2)
            except Exception as e:
                print(f"保存配置文件失败: {e}")

    def _build_image_record(self, img_id, raw_href, cover_hrefs, cover_ids):
        """读取单张图片文件头构建列表元数据（不触发完整像素解码）"""
        href = normalize_manifest_href(raw_href)
        data = self.bk.readfile(img_id)
        size = len(data) if data else 0
        filename = posixpath.basename(href)
        ext = filename.rsplit('.', 1)[-1].upper() if '.' in filename else 'UNKNOWN'

        w, h = 0, 0
        is_animated = False
        has_transparency = False
        if data:
            try:
                with Image.open(BytesIO(data)) as tmp_img:
                    w, h = tmp_img.size
                    is_animated = bool(getattr(tmp_img, 'is_animated', False))
                    has_transparency = bool(_image_has_transparency(tmp_img))
                    fmt_upper = (tmp_img.format or ext).upper()
                    if fmt_upper in _EXIF_ORIENT_FORMATS and ('exif' in tmp_img.info or fmt_upper in ('TIFF', 'TIF')):
                        exif = tmp_img.getexif()
                        if exif and exif.get(0x0112) in (5, 6, 7, 8):
                            w, h = h, w
            except Exception:
                pass

        bookpath = normalize_bookpath(self.bk.id_to_bookpath(img_id)) if hasattr(self.bk, 'id_to_bookpath') else href
        return {
            'id': img_id,
            'href': href,
            'bookpath': bookpath,
            'filename': filename,
            'size': size,
            'format': ext,
            'width': w,
            'height': h,
            'selected': False,
            'rotate': 0,
            'is_cover': (img_id in cover_ids or href in cover_hrefs),
            'is_animated': is_animated,
            'has_transparency': has_transparency,
            '_fn_low': filename.lower(),
            '_href_low': href.lower(),
            '_res_str': f"{w}×{h}" if (w > 0 and h > 0) else "—",
            '_size_str': format_bytes(size),
        }

    @staticmethod
    def _format_status_badges(img):
        """生成表格状态/旋转列文本（供整表刷新与单行原地旋转更新共用）"""
        rot = img.get('rotate', 0) % 360
        badges = []
        if img.get('is_cover'):
            badges.append("封面")
        if img.get('is_animated'):
            badges.append("动图")
        if img.get('has_transparency'):
            badges.append("透明")
        if rot == 90:
            badges.append("↻ 90°")
        elif rot == 180:
            badges.append("180°")
        elif rot == 270:
            badges.append("↺ 90°")
        elif rot != 0:
            badges.append(f"↻ {rot}°")
        return " · ".join(badges)

    def _rebuild_image_caches(self):
        """单次遍历预计算跨目录重名计数与固定汇总指标，避免筛选/点选时重复扫描"""
        name_counts = {}
        cover_cnt = 0
        anim_cnt = 0
        trans_cnt = 0
        for img in self.images:
            fn_low = img.get('_fn_low')
            if fn_low is None:
                fn_low = img['filename'].lower()
                img['_fn_low'] = fn_low
            if '_href_low' not in img:
                img['_href_low'] = img['href'].lower()
            if '_res_str' not in img:
                w, h = img.get('width', 0), img.get('height', 0)
                img['_res_str'] = f"{w}×{h}" if (w > 0 and h > 0) else "—"
            if '_size_str' not in img:
                img['_size_str'] = format_bytes(img['size'])
            name_counts[fn_low] = name_counts.get(fn_low, 0) + 1
            if img.get('is_cover'):
                cover_cnt += 1
            if img.get('is_animated'):
                anim_cnt += 1
            if img.get('has_transparency'):
                trans_cnt += 1
        self._name_counts = name_counts
        self._cached_cover_cnt = cover_cnt
        self._cached_anim_cnt = anim_cnt
        self._cached_trans_cnt = trans_cnt
        self._cache_images_sig = (id(self.images), len(self.images))

    def _ensure_image_caches(self):
        if getattr(self, '_cache_images_sig', None) != (id(self.images), len(self.images)):
            self._rebuild_image_caches()

    def init_data(self):
        """遍历电子书位图资源，仅解析文件头获取分辨率与动图标识，避免启动时全图解码"""
        if self.bk is None:
            return

        self.images.clear()
        cover_hrefs, cover_ids, _, _ = self._get_cover_hrefs_and_ids()
        try:
            for img_id, raw_href, mime in self.bk.image_iter():
                if mime == 'image/svg+xml' or raw_href.lower().endswith('.svg'):
                    continue
                try:
                    self.images.append(self._build_image_record(img_id, raw_href, cover_hrefs, cover_ids))
                except Exception as e:
                    print(f"读取图片 {img_id} 失败: {e}")
        except Exception as iter_err:
            print(f"遍历电子书图片失败: {iter_err}")
        self._rebuild_image_caches()

    def _start_init_load(self):
        """非阻塞增量启动加载：小书同步秒开，大图册按批次异步加载并实时更新状态栏，避免建窗前白屏卡顿"""
        if self.bk is None:
            return
        self.images.clear()
        cover_hrefs, cover_ids, _, _ = self._get_cover_hrefs_and_ids()
        pending = []
        try:
            for img_id, raw_href, mime in self.bk.image_iter():
                if mime == 'image/svg+xml' or raw_href.lower().endswith('.svg'):
                    continue
                pending.append((img_id, raw_href))
        except Exception as iter_err:
            print(f"遍历电子书图片失败: {iter_err}")
            self.refresh_tree()
            return

        if len(pending) <= 40 or self.root is None:
            for img_id, raw_href in pending:
                try:
                    self.images.append(self._build_image_record(img_id, raw_href, cover_hrefs, cover_ids))
                except Exception as e:
                    print(f"读取图片 {img_id} 失败: {e}")
            self._rebuild_image_caches()
            self.refresh_tree()
            return

        self._is_loading_images = True
        self._init_pending_items = pending
        self._init_cover_info = (cover_hrefs, cover_ids)
        self._init_load_index = 0
        self._set_ui_enabled(False)
        if hasattr(self, 'lbl_status'):
            self.lbl_status.config(text=f"正在加载图片列表 (0/{len(pending)})...")
        self._init_load_job = self.root.after(1, self._load_init_chunk)

    def _load_init_chunk(self):
        self._init_load_job = None
        if self._is_cancelled or not self._init_pending_items:
            self._is_loading_images = False
            return
        pending = self._init_pending_items
        cover_hrefs, cover_ids = self._init_cover_info
        total = len(pending)
        idx = self._init_load_index
        deadline = time.monotonic() + INIT_LOAD_TIME_BUDGET_S
        loaded_in_chunk = 0
        while idx < total:
            img_id, raw_href = pending[idx]
            try:
                self.images.append(self._build_image_record(img_id, raw_href, cover_hrefs, cover_ids))
            except Exception as e:
                print(f"读取图片 {img_id} 失败: {e}")
            idx += 1
            loaded_in_chunk += 1
            if loaded_in_chunk >= 1 and time.monotonic() >= deadline:
                break
        self._init_load_index = idx
        if idx < total:
            if hasattr(self, 'lbl_status'):
                self.lbl_status.config(text=f"正在加载图片列表 ({idx}/{total})...")
            if not self._is_cancelled and self.root is not None:
                self._init_load_job = self.root.after(1, self._load_init_chunk)
        else:
            self._init_pending_items = None
            self._init_cover_info = None
            self._is_loading_images = False
            self._rebuild_image_caches()
            self._set_ui_enabled(True)
            self.refresh_tree()

    def _refresh_images_incremental(self, inplace_ids, renamed_id_map):
        """
        批处理完成后仅增量重读发生变动的图片条目（O(变更数) 而非全书重读），
        大幅降低大书单次批处理尾延迟；遇到异常时自动安全回退全量 init_data()。
        """
        if self.bk is None:
            return
        if not inplace_ids and not renamed_id_map:
            return
        try:
            cover_hrefs, cover_ids, _, _ = self._get_cover_hrefs_and_ids()
            changed_old_ids = set(inplace_ids) | set(renamed_id_map.keys())
            new_images = []
            seen_final_ids = set()
            for img in self.images:
                old_id = img['id']
                if old_id not in changed_old_ids:
                    img['selected'] = False
                    img['is_cover'] = (old_id in cover_ids or img['href'] in cover_hrefs)
                    new_images.append(img)
                    seen_final_ids.add(old_id)
                    continue
                target_id = renamed_id_map.get(old_id, old_id)
                raw_href = self.bk.id_to_href(target_id)
                if not raw_href:
                    raise RuntimeError(f"增量刷新无法解析目标条目 {target_id}")
                rec = self._build_image_record(target_id, raw_href, cover_hrefs, cover_ids)
                new_images.append(rec)
                seen_final_ids.add(target_id)
            if len(seen_final_ids) != len(new_images):
                raise RuntimeError("增量刷新检测到重复 ID，回退全量扫描")
            self.images = new_images
            self._rebuild_image_caches()
        except Exception as inc_err:
            print(f"增量刷新图片列表失败，回退全量刷新: {inc_err}")
            self.init_data()

    def build_ui(self):
        self._managed_widgets = []

        self.main_wrapper = ttk.Frame(self.root)
        self.main_wrapper.pack(fill=tk.BOTH, expand=True)

        self.main_wrapper.columnconfigure(0, weight=1)
        self.main_wrapper.columnconfigure(1, weight=0)
        self.main_wrapper.rowconfigure(0, weight=1)

        self.left_frame = ttk.Frame(self.main_wrapper)
        self.right_frame = ttk.Frame(self.main_wrapper)

        self.left_frame.grid(row=0, column=0, sticky='nsew', padx=(15, 7.5), pady=15)
        self.right_frame.grid(row=0, column=1, sticky='nsew', padx=(7.5, 15), pady=15)

        self.build_left_panel(self.left_frame)
        self.build_right_panel(self.right_frame)

        self.update_states()

        def _is_text_input_widget(widget):
            return isinstance(widget, (tk.Entry, ttk.Entry, ttk.Spinbox, tk.Text, ttk.Combobox))

        def _on_ctrl_a(event):
            if _is_text_input_widget(event.widget):
                return None
            self.select_all()
            return "break"

        def _on_return(event):
            if _is_text_input_widget(event.widget):
                return None
            if isinstance(event.widget, (tk.Button, ttk.Button, ttk.Checkbutton, ttk.Radiobutton)):
                return None
            self.run_process()
            return "break"

        def _on_escape(event):
            if event.widget is not None and event.widget.winfo_toplevel() != self.root:
                return None
            if _is_text_input_widget(event.widget):
                if event.widget is getattr(self, 'entry_search', None) and self.var_search.get():
                    self._clear_search_now()
                    return "break"
                return None
            if hasattr(self, 'var_search') and self.var_search.get():
                self._clear_search_now()
                return "break"
            self.cancel_all_changes()
            return "break"

        def _on_ctrl_f(event):
            if hasattr(self, 'entry_search') and not self._ui_disabled:
                self.entry_search.focus_set()
                self.entry_search.select_range(0, tk.END)
                return "break"
            return None

        self.root.bind('<Control-a>', _on_ctrl_a)
        self.root.bind('<Control-A>', _on_ctrl_a)
        self.root.bind('<Control-f>', _on_ctrl_f)
        self.root.bind('<Control-F>', _on_ctrl_f)
        self.root.bind('<Return>', _on_return)
        self.root.bind('<Escape>', _on_escape)

    def build_left_panel(self, parent):
        filter_frame = ttk.LabelFrame(parent, text=" 快速筛选 ")
        filter_frame.pack(fill=tk.X, side=tk.TOP, pady=5)

        inner_filter_top = ttk.Frame(filter_frame, padding=(8, 6, 8, 2))
        inner_filter_top.pack(fill=tk.X)

        self.var_jpg = tk.BooleanVar(value=True)
        self.var_png = tk.BooleanVar(value=True)
        self.var_webp = tk.BooleanVar(value=True)
        self.var_other = tk.BooleanVar(value=True)

        cb_jpg = ttk.Checkbutton(inner_filter_top, text="JPEG", variable=self.var_jpg, command=self.apply_filter)
        cb_jpg.pack(side=tk.LEFT, padx=4)
        cb_png = ttk.Checkbutton(inner_filter_top, text="PNG", variable=self.var_png, command=self.apply_filter)
        cb_png.pack(side=tk.LEFT, padx=4)
        cb_webp = ttk.Checkbutton(inner_filter_top, text="WEBP", variable=self.var_webp, command=self.apply_filter)
        cb_webp.pack(side=tk.LEFT, padx=4)
        cb_other = ttk.Checkbutton(inner_filter_top, text="其他", variable=self.var_other, command=self.apply_filter)
        cb_other.pack(side=tk.LEFT, padx=4)

        self.var_protect_cover = tk.BooleanVar(value=self.prefs.get('protect_cover', False))
        cb_protect_cover = ttk.Checkbutton(inner_filter_top, text="保护封面", variable=self.var_protect_cover, command=self.apply_filter)
        cb_protect_cover.pack(side=tk.LEFT, padx=(10, 4))

        self.var_protect_transparent = tk.BooleanVar(value=self.prefs.get('protect_transparent', False))
        cb_protect_transparent = ttk.Checkbutton(inner_filter_top, text="保护透明图", variable=self.var_protect_transparent, command=self.apply_filter)
        cb_protect_transparent.pack(side=tk.LEFT, padx=4)

        btn_rev = ttk.Button(inner_filter_top, text="反 选", command=self.select_reverse, width=6)
        btn_rev.pack(side=tk.RIGHT, padx=4)
        btn_all = ttk.Button(inner_filter_top, text="全 选", command=self.select_all, width=6)
        btn_all.pack(side=tk.RIGHT, padx=4)

        inner_filter_bot = ttk.Frame(filter_frame, padding=(8, 2, 8, 6))
        inner_filter_bot.pack(fill=tk.X)

        ttk.Label(inner_filter_bot, text="搜索:").pack(side=tk.LEFT, padx=(4, 4))
        self.var_search = tk.StringVar(value="")
        self.entry_search = ttk.Entry(inner_filter_bot, textvariable=self.var_search, width=22)
        self.entry_search.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 4))

        def _schedule_search(*_args):
            if self._ui_disabled:
                return
            if self._search_job and self.root:
                try:
                    self.root.after_cancel(self._search_job)
                except Exception:
                    pass
                self._search_job = None
            if not self._is_cancelled and self.root:
                self._search_job = self.root.after(100, self.apply_filter)

        self._search_trace_id = self.var_search.trace_add('write', _schedule_search)

        def _clear_search():
            if self._ui_disabled:
                return
            if self.var_search.get():
                self.var_search.set("")
                if self._search_job and self.root:
                    try:
                        self.root.after_cancel(self._search_job)
                    except Exception:
                        pass
                    self._search_job = None
                self.apply_filter()

        self._clear_search_now = _clear_search
        btn_clear_search = ttk.Button(inner_filter_bot, text="×", command=_clear_search, width=2)
        btn_clear_search.pack(side=tk.LEFT, padx=(0, 12))

        self.var_filter_small = tk.BooleanVar(value=self.prefs.get('filter_small', False))
        cb_filter_small = ttk.Checkbutton(inner_filter_bot, text="过滤小图 (<", variable=self.var_filter_small, command=self.apply_filter)
        cb_filter_small.pack(side=tk.LEFT, padx=(0, 2))

        self.sp_small_kb = ttk.Spinbox(inner_filter_bot, from_=0, to=99999, width=5, command=self.apply_filter)
        self.sp_small_kb.set(self.prefs.get('small_threshold_kb', SMALL_FILE_THRESHOLD_BYTES // 1024))
        self.sp_small_kb.pack(side=tk.LEFT)
        self.sp_small_kb.bind('<Return>', lambda _e: self.apply_filter())
        self.sp_small_kb.bind('<FocusOut>', lambda _e: self.apply_filter())
        ttk.Label(inner_filter_bot, text="KB)").pack(side=tk.LEFT, padx=(2, 4))

        self._managed_widgets.extend([
            cb_jpg, cb_png, cb_webp, cb_other, cb_filter_small, cb_protect_cover, cb_protect_transparent,
            btn_rev, btn_all, self.entry_search, btn_clear_search, self.sp_small_kb
        ])

        rot_frame = ttk.LabelFrame(parent, text=" 图片旋转 ")
        rot_frame.pack(fill=tk.X, side=tk.TOP, pady=5)

        inner_rot = ttk.Frame(rot_frame, padding=8)
        inner_rot.pack(fill=tk.X)

        btn_rot_cw = ttk.Button(inner_rot, text="↻ 顺时针 90°", command=lambda: self.rotate_selected(90))
        btn_rot_cw.pack(side=tk.LEFT, padx=5)
        btn_rot_ccw = ttk.Button(inner_rot, text="↺ 逆时针 90°", command=lambda: self.rotate_selected(-90))
        btn_rot_ccw.pack(side=tk.LEFT, padx=5)
        btn_rot_reset = ttk.Button(inner_rot, text="✖ 重置旋转", command=lambda: self.rotate_selected(0))
        btn_rot_reset.pack(side=tk.LEFT, padx=5)

        self._managed_widgets.extend([btn_rot_cw, btn_rot_ccw, btn_rot_reset])

        tree_frame = ttk.Frame(parent)
        tree_frame.pack(side=tk.TOP, fill=tk.BOTH, expand=True)

        tree_frame.rowconfigure(0, weight=1)
        tree_frame.columnconfigure(0, weight=1)

        self._col_titles = {
            'Name': '文件名称',
            'Format': '格式',
            'Resolution': '分辨率',
            'Size': '体积',
            'Status': '状态/旋转',
        }
        self.tree = ttk.Treeview(
            tree_frame,
            columns=('Name', 'Format', 'Resolution', 'Size', 'Status'),
            show='headings',
            selectmode="extended"
        )
        self.tree.heading('Name', text='文件名称', command=lambda: self.toggle_sort('Name'))
        self.tree.column('Name', minwidth=self._sc(140), anchor='w')
        self.tree.heading('Format', text='格式', command=lambda: self.toggle_sort('Format'))
        self.tree.column('Format', minwidth=self._sc(55), anchor='center')
        self.tree.heading('Resolution', text='分辨率', command=lambda: self.toggle_sort('Resolution'))
        self.tree.column('Resolution', minwidth=self._sc(85), anchor='center')
        self.tree.heading('Size', text='体积', command=lambda: self.toggle_sort('Size'))
        self.tree.column('Size', minwidth=self._sc(75), anchor='center')
        self.tree.heading('Status', text='状态/旋转')
        self.tree.column('Status', minwidth=self._sc(75), anchor='center')

        def _apply_tree_widths(w):
            self._tree_resize_job = None
            if not self.tree.winfo_exists():
                return
            name_w = int(w * 0.40)
            fmt_w = max(55, int(w * 0.11))
            res_w = max(85, int(w * 0.17))
            size_w = max(75, int(w * 0.15))
            status_w = max(75, w - name_w - fmt_w - res_w - size_w)

            self.tree.column('Name', width=name_w)
            self.tree.column('Format', width=fmt_w)
            self.tree.column('Resolution', width=res_w)
            self.tree.column('Size', width=size_w)
            self.tree.column('Status', width=status_w)

        def _on_tree_resize(event):
            w = event.width
            if getattr(self.tree, '_last_width', None) != w and w > 120:
                first_layout = (getattr(self.tree, '_last_width', None) is None)
                self.tree._last_width = w
                if self._tree_resize_job and self.root:
                    try:
                        self.root.after_cancel(self._tree_resize_job)
                    except Exception:
                        pass
                    self._tree_resize_job = None
                if first_layout:
                    _apply_tree_widths(w)
                elif not self._is_cancelled and self.root:
                    self._tree_resize_job = self.root.after(25, lambda cur_w=w: _apply_tree_widths(cur_w))

        self.tree.bind('<Configure>', _on_tree_resize)
        self.tree.tag_configure('even', background=self.theme['stripe_even'])
        self.tree.tag_configure('odd', background=self.theme['stripe_odd'])

        yscrollbar = ttk.Scrollbar(tree_frame, orient=tk.VERTICAL, command=self.tree.yview)
        self.tree.configure(yscroll=yscrollbar.set)

        self.tree.grid(row=0, column=0, sticky='nsew')
        yscrollbar.grid(row=0, column=1, sticky='ns')

        status_bar = ttk.Frame(parent, padding=(4, 6, 4, 0))
        status_bar.pack(side=tk.BOTTOM, fill=tk.X)
        self.lbl_status = ttk.Label(status_bar, text="", font=(self.os_font, 9), foreground=self.theme['fg_muted'])
        self.lbl_status.pack(side=tk.LEFT, fill=tk.X, expand=True)

        self.tree.bind('<<TreeviewSelect>>', self.on_tree_select)
        self.tree.bind('<Double-1>', self.on_tree_double_click)

        self.refresh_tree()

    def _set_panel_open(self, key, is_open):
        """统一控制折叠面板展开/收起及视觉高亮状态（展开即启用，折叠即关闭）"""
        info = self._panels.get(key)
        if not info:
            return
        self.panel_states[key] = is_open
        inner, lbl_icon, lbl_title, title, _ = info
        if is_open:
            inner.pack(fill=tk.X, expand=True, pady=(2, 5))
            lbl_icon.config(text="▼", foreground=self.theme['panel_active'])
            lbl_title.config(text=f" {title}  ● 已启用", foreground=self.theme['panel_active'])
        else:
            inner.pack_forget()
            lbl_icon.config(text="▶", foreground=self.theme['panel_inactive'])
            lbl_title.config(text=f" {title}", foreground=self.theme['panel_inactive'])

    def _create_collapsible(self, parent, title, key, mode_group=None):
        card = ttk.Frame(parent)
        card.pack(fill=tk.X, padx=5, pady=4)

        header = ttk.Frame(card, cursor="hand2")
        header.pack(fill=tk.X, expand=True)

        is_open = self._is_panel_open(key)
        self.panel_states[key] = is_open

        lbl_icon = tk.Label(
            header,
            text="▼" if is_open else "▶",
            font=(self.os_font, 9, "bold"),
            foreground=self.theme['panel_active'] if is_open else self.theme['panel_inactive'],
            background=self.bg_color,
            cursor="hand2",
            width=2
        )
        lbl_icon.pack(side=tk.LEFT, padx=(2, 0))

        lbl_title = tk.Label(
            header,
            text=f" {title}  ● 已启用" if is_open else f" {title}",
            font=(self.os_font, 10, "bold"),
            foreground=self.theme['panel_active'] if is_open else self.theme['panel_inactive'],
            background=self.bg_color,
            cursor="hand2",
            anchor='w'
        )
        lbl_title.pack(side=tk.LEFT, fill=tk.X, expand=True, pady=4)

        inner = ttk.Frame(card, padding=(10, 5, 10, 5))
        self._panels[key] = (inner, lbl_icon, lbl_title, title, mode_group)

        def toggle(event=None):
            if self._ui_disabled:
                return
            new_state = not self._is_panel_open(key)
            if new_state and mode_group is not None:
                # 展开互斥功能组时自动折叠其他冲突功能组，无需二次勾选确认
                for other_key, other_info in self._panels.items():
                    other_group = other_info[4]
                    if other_key != key and other_group is not None and other_group != mode_group:
                        if self._is_panel_open(other_key):
                            self._set_panel_open(other_key, False)
            self._set_panel_open(key, new_state)
            self.update_states()

        header.bind("<Button-1>", toggle)
        lbl_icon.bind("<Button-1>", toggle)
        lbl_title.bind("<Button-1>", toggle)

        if is_open:
            inner.pack(fill=tk.X, expand=True, pady=(2, 5))

        return inner

    def build_right_panel(self, parent):
        self.action_frame = ttk.Frame(parent)
        self.action_frame.pack(side=tk.BOTTOM, fill=tk.X, padx=5, pady=5)

        self.btn_run = ttk.Button(self.action_frame, text="🚀 执 行 处 理", command=self._on_run_button_click, style="Accent.TButton")
        self.btn_run.pack(fill=tk.X, expand=True, ipady=8)

        self.btn_cancel_all = ttk.Button(
            self.action_frame,
            text="✖ 取消全部修改",
            command=self.cancel_all_changes,
            style="Cancel.TButton"
        )
        self.btn_cancel_all.pack(fill=tk.X, expand=True, ipady=4, pady=(6, 0))

        scroll_container = ttk.Frame(parent)
        scroll_container.pack(side=tk.TOP, fill=tk.BOTH, expand=True)
        self._right_scroll_container = scroll_container

        canvas = tk.Canvas(scroll_container, bg=self.bg_color, highlightthickness=0, borderwidth=0, width=self._sc(340))
        self._right_canvas = canvas

        options_frame = ttk.Frame(canvas)
        options_frame.columnconfigure(0, weight=1)
        canvas_window = canvas.create_window((0, 0), window=options_frame, anchor="nw")

        def _update_scroll_region():
            if canvas.winfo_exists():
                bbox = canvas.bbox("all")
                canvas.configure(scrollregion=bbox)
                content_h = (bbox[3] - bbox[1]) if bbox else 0
                self._right_content_height = content_h
                if bbox and content_h <= canvas.winfo_height():
                    canvas.yview_moveto(0)

        def _on_frame_configure(event):
            if self._scroll_job and self.root:
                try:
                    self.root.after_cancel(self._scroll_job)
                except Exception:
                    pass
                self._scroll_job = None
            if not self._is_cancelled:
                self._scroll_job = self.root.after(15, _update_scroll_region)

        def _update_canvas_width(w):
            if canvas.winfo_exists():
                canvas.itemconfig(canvas_window, width=w)
                _update_scroll_region()

        def _on_canvas_configure(event):
            w = event.width
            if getattr(canvas, '_last_width', None) != w:
                canvas._last_width = w
                if self._resize_job and self.root:
                    try:
                        self.root.after_cancel(self._resize_job)
                    except Exception:
                        pass
                    self._resize_job = None
                if not self._is_cancelled:
                    self._resize_job = self.root.after(15, lambda: _update_canvas_width(w))
            else:
                _on_frame_configure(event)

        options_frame.bind("<Configure>", _on_frame_configure)
        canvas.bind("<Configure>", _on_canvas_configure)

        def _on_mousewheel(event):
            if not canvas.winfo_exists():
                return
            if event.widget is not None:
                try:
                    if event.widget.winfo_toplevel() != self.root:
                        return
                except Exception:
                    pass
            # 仅当鼠标指针实际位于右侧参数滚动容器内时才响应滚轮，彻底避免与左侧 Treeview 串扰
            try:
                target_w = self.root.winfo_containing(event.x_root, event.y_root)
            except Exception:
                target_w = None
            in_right = False
            cur_w = target_w
            while cur_w is not None:
                if cur_w is scroll_container or cur_w is canvas:
                    in_right = True
                    break
                cur_w = getattr(cur_w, 'master', None)
            if not in_right:
                return
            content_h = self._right_content_height
            if content_h <= 0:
                bbox = canvas.bbox("all")
                if not bbox:
                    return
                content_h = bbox[3] - bbox[1]
                self._right_content_height = content_h
            if content_h <= canvas.winfo_height():
                canvas.yview_moveto(0)
                return

            if event.num == 4:
                canvas.yview_scroll(-1, "units")
            elif event.num == 5:
                canvas.yview_scroll(1, "units")
            elif event.delta:
                if sys.platform == "darwin":
                    step = -1 if event.delta > 0 else 1
                    canvas.yview_scroll(step * max(1, abs(int(event.delta))), "units")
                else:
                    step = int(-1 * (event.delta / 120))
                    if step == 0:
                        step = -1 if event.delta > 0 else 1
                    canvas.yview_scroll(step, "units")

        self.root.bind("<MouseWheel>", _on_mousewheel, add="+")
        self.root.bind("<Button-4>", _on_mousewheel, add="+")
        self.root.bind("<Button-5>", _on_mousewheel, add="+")
        canvas.pack(fill=tk.BOTH, expand=True)

        # 1. 格式转化（展开即启用，折叠即关闭）
        inner_conv = self._create_collapsible(options_frame, "格式转化", "panel_conv", mode_group='format')
        inner_conv.columnconfigure(0, weight=1)
        inner_conv.columnconfigure(1, weight=0)

        def _sanitize_choice(raw_val, allowed, default_val):
            return raw_val if raw_val in allowed else default_val

        def _sanitize_level_str(raw_val, default_val='2级'):
            try:
                lv = int(str(raw_val).replace("级", "").strip())
                if 0 <= lv <= 9:
                    return f"{lv}级"
            except Exception:
                pass
            return default_val

        ttk.Label(inner_conv, text="目标图片格式:").grid(row=0, column=0, sticky=tk.W, pady=5)
        self.combo_conv = ttk.Combobox(inner_conv, values=["JPEG", "PNG", "WEBP"], state="readonly", width=10)
        self.combo_conv.set(_sanitize_choice(self.prefs.get('combo_conv', 'JPEG'), ("JPEG", "PNG", "WEBP"), 'JPEG'))
        self.combo_conv.grid(row=0, column=1, sticky=tk.E, pady=5, padx=(5, 0))
        self.combo_conv.bind('<<ComboboxSelected>>', lambda e: self.update_states())

        self.var_conv_type = tk.StringVar(value=_sanitize_choice(self.prefs.get('conv_type', 'quality'), ('quality', 'lossless'), 'quality'))
        self.rb_conv_lossless = ttk.Radiobutton(inner_conv, text="无损转换", variable=self.var_conv_type, value="lossless", command=self.update_states)
        self.rb_conv_lossless.grid(row=1, column=0, sticky=tk.W, pady=5)

        self.combo_conv_lossless_level = ttk.Combobox(inner_conv, values=[f"{i}级" for i in range(10)], state="readonly", width=10)
        self.combo_conv_lossless_level.set(_sanitize_level_str(self.prefs.get('conv_lossless_lvl', '2级')))
        self.combo_conv_lossless_level.grid(row=1, column=1, sticky=tk.E, pady=5, padx=(5, 0))

        self.rb_conv_qlty = ttk.Radiobutton(inner_conv, text="质量压缩", variable=self.var_conv_type, value="quality", command=self.update_states)
        self.rb_conv_qlty.grid(row=2, column=0, sticky=tk.W, pady=5)

        self.sp_conv_qlty = ttk.Spinbox(inner_conv, from_=5, to=100, width=10)
        self.sp_conv_qlty.set(self.prefs.get('conv_qlty', 80))
        self.sp_conv_qlty.grid(row=2, column=1, sticky=tk.E, pady=5, padx=(5, 0))

        self.var_conv_keep_smaller = tk.BooleanVar(value=self.prefs.get('conv_keep_smaller', False))
        self.chk_conv_keep_smaller = ttk.Checkbutton(
            inner_conv,
            text="防体积膨胀 (不小于原图则保留原格式)",
            variable=self.var_conv_keep_smaller
        )
        self.chk_conv_keep_smaller.grid(row=3, column=0, columnspan=2, sticky=tk.W, pady=(6, 2))

        self.var_conv_auto_grayscale = tk.BooleanVar(value=self.prefs.get('conv_auto_grayscale', False))
        self.chk_conv_auto_grayscale = ttk.Checkbutton(
            inner_conv,
            text="黑白/灰度图自动降色",
            variable=self.var_conv_auto_grayscale
        )
        self.chk_conv_auto_grayscale.grid(row=4, column=0, columnspan=2, sticky=tk.W, pady=(2, 2))

        self.var_conv_progressive_jpeg = tk.BooleanVar(value=self.prefs.get('conv_progressive_jpeg', False))
        self.chk_conv_progressive_jpeg = ttk.Checkbutton(
            inner_conv,
            text="渐进式 JPEG (Progressive，通常更小)",
            variable=self.var_conv_progressive_jpeg
        )
        self.chk_conv_progressive_jpeg.grid(row=5, column=0, columnspan=2, sticky=tk.W, pady=(2, 2))

        # 2. 质量压缩（展开即启用，可与图片缩放同时展开）
        inner_qlty = self._create_collapsible(options_frame, "质量压缩", "panel_qlty", mode_group='quality')
        inner_qlty.columnconfigure(0, weight=1)
        inner_qlty.columnconfigure(1, weight=0)

        ttk.Label(inner_qlty, text="JPEG 输出质量:").grid(row=0, column=0, sticky=tk.W, pady=5)
        self.sp_jpeg_qlty = ttk.Spinbox(inner_qlty, from_=5, to=95, width=10)
        self.sp_jpeg_qlty.set(self.prefs.get('jpeg_qlty', 80))
        self.sp_jpeg_qlty.grid(row=0, column=1, sticky=tk.E, pady=5, padx=(5, 0))

        ttk.Label(inner_qlty, text="WEBP 输出质量:").grid(row=1, column=0, sticky=tk.W, pady=5)
        self.sp_webp_qlty = ttk.Spinbox(inner_qlty, from_=5, to=100, width=10)
        self.sp_webp_qlty.set(self.prefs.get('webp_qlty', 80))
        self.sp_webp_qlty.grid(row=1, column=1, sticky=tk.E, pady=5, padx=(5, 0))

        self.var_keep_smaller = tk.BooleanVar(value=self.prefs.get('keep_smaller', True))
        chk_keep_smaller = ttk.Checkbutton(inner_qlty, text="防体积膨胀保护 (不大于原图)", variable=self.var_keep_smaller)
        chk_keep_smaller.grid(row=2, column=0, columnspan=2, sticky=tk.W, pady=(6, 2))

        self.var_auto_grayscale = tk.BooleanVar(value=self.prefs.get('auto_grayscale', False))
        chk_auto_grayscale = ttk.Checkbutton(inner_qlty, text="黑白/灰度图自动降色", variable=self.var_auto_grayscale)
        chk_auto_grayscale.grid(row=3, column=0, columnspan=2, sticky=tk.W, pady=(2, 2))

        self.var_progressive_jpeg = tk.BooleanVar(value=self.prefs.get('progressive_jpeg', False))
        chk_progressive_jpeg = ttk.Checkbutton(inner_qlty, text="渐进式 JPEG (Progressive，通常更小)", variable=self.var_progressive_jpeg)
        chk_progressive_jpeg.grid(row=4, column=0, columnspan=2, sticky=tk.W, pady=(2, 2))

        # 3. 图片缩放（独立功能组：展开即启用，可与格式转化/质量压缩/高级无损压缩同时展开）
        inner_scale = self._create_collapsible(options_frame, "图片缩放", "panel_scale", mode_group=None)
        inner_scale.columnconfigure(0, weight=1)
        inner_scale.columnconfigure(1, weight=0)

        self.var_scale_type = tk.StringVar(value=_sanitize_choice(self.prefs.get('scale_type', 'percent'), ('percent', 'width', 'height', 'max_edge'), 'percent'))

        self.rb_scale_percent = ttk.Radiobutton(inner_scale, text="按百分比缩放", variable=self.var_scale_type, value="percent", command=self.update_states)
        self.rb_scale_percent.grid(row=0, column=0, sticky=tk.W, pady=4)

        self.sp_scale_percent = ttk.Spinbox(inner_scale, from_=1, to=500, width=10)
        self.sp_scale_percent.set(self.prefs.get('scale_percent', 50))
        self.sp_scale_percent.grid(row=0, column=1, sticky=tk.E, pady=4, padx=(5, 0))

        self.rb_scale_width = ttk.Radiobutton(inner_scale, text="按指定宽度缩放", variable=self.var_scale_type, value="width", command=self.update_states)
        self.rb_scale_width.grid(row=1, column=0, sticky=tk.W, pady=4)

        self.sp_scale_width = ttk.Spinbox(inner_scale, from_=1, to=10000, width=10)
        self.sp_scale_width.set(self.prefs.get('scale_width', 800))
        self.sp_scale_width.grid(row=1, column=1, sticky=tk.E, pady=4, padx=(5, 0))

        self.rb_scale_height = ttk.Radiobutton(inner_scale, text="按指定高度缩放", variable=self.var_scale_type, value="height", command=self.update_states)
        self.rb_scale_height.grid(row=2, column=0, sticky=tk.W, pady=4)

        self.sp_scale_height = ttk.Spinbox(inner_scale, from_=1, to=10000, width=10)
        self.sp_scale_height.set(self.prefs.get('scale_height', 800))
        self.sp_scale_height.grid(row=2, column=1, sticky=tk.E, pady=4, padx=(5, 0))

        self.rb_scale_max_edge = ttk.Radiobutton(inner_scale, text="按长边上限缩放", variable=self.var_scale_type, value="max_edge", command=self.update_states)
        self.rb_scale_max_edge.grid(row=3, column=0, sticky=tk.W, pady=4)

        self.sp_scale_max_edge = ttk.Spinbox(inner_scale, from_=1, to=10000, width=10)
        self.sp_scale_max_edge.set(self.prefs.get('scale_max_edge', 1600))
        self.sp_scale_max_edge.grid(row=3, column=1, sticky=tk.E, pady=4, padx=(5, 0))

        self.var_no_upscale = tk.BooleanVar(value=self.prefs.get('no_upscale', True))
        self.chk_no_upscale = ttk.Checkbutton(inner_scale, text="仅缩小，不放大 (宽/高/长边)", variable=self.var_no_upscale)
        self.chk_no_upscale.grid(row=4, column=0, columnspan=2, sticky=tk.W, pady=(5, 2))

        # 4. 高级压缩（展开即启用无损压缩，可选附加 PNG 8位位深压缩）
        inner_adv = self._create_collapsible(options_frame, "高级无损压缩", "panel_adv", mode_group='advanced')
        inner_adv.columnconfigure(0, weight=1)
        inner_adv.columnconfigure(1, weight=0)

        ttk.Label(inner_adv, text="无损压缩级别:").grid(row=0, column=0, sticky=tk.W, pady=5)
        self.combo_adv_lossless = ttk.Combobox(inner_adv, values=[f"{i}级" for i in range(10)], state="readonly", width=10)
        self.combo_adv_lossless.set(_sanitize_level_str(self.prefs.get('lossless_lvl', '2级')))
        self.combo_adv_lossless.grid(row=0, column=1, sticky=tk.E, padx=(5, 0))

        initial_depth_val = bool(self.prefs.get('depth_cmp', False))
        self.var_colordepth_cmp = tk.BooleanVar(value=initial_depth_val)

        depth_label = "附加位深压缩 (PNG转8位)" if HAS_IMAGEQUANT else "附加位深压缩 (PNG转8位·内置降级)"
        self.chk_depth_cmp = ttk.Checkbutton(
            inner_adv,
            text=depth_label,
            variable=self.var_colordepth_cmp,
            command=self.update_states
        )
        self.chk_depth_cmp.grid(row=1, column=0, columnspan=2, sticky=tk.W, pady=(8, 2))

        # 5. 隐私与清理（独立功能组：折叠即整体关闭，展开按勾选生效）
        inner_meta = self._create_collapsible(options_frame, "隐私与清理", "panel_meta", mode_group=None)
        inner_meta.columnconfigure(0, weight=1)

        self.var_strip_meta = tk.BooleanVar(value=self.prefs.get('strip_meta', False))
        chk_strip_meta = ttk.Checkbutton(inner_meta, text="清除图片元数据 (EXIF等)", variable=self.var_strip_meta, command=self.check_run_state)
        chk_strip_meta.grid(row=0, column=0, sticky=tk.W)

        self.var_batch_rename = tk.BooleanVar(value=self.prefs.get('batch_rename', False))
        chk_batch_rename = ttk.Checkbutton(inner_meta, text="按HTML调用顺序批量重命名", variable=self.var_batch_rename, command=self.update_states)
        chk_batch_rename.grid(row=1, column=0, sticky=tk.W, pady=(6, 0))

        rename_sub = ttk.Frame(inner_meta)
        rename_sub.grid(row=2, column=0, sticky=tk.EW, pady=(6, 2), padx=(18, 0))
        rename_sub.columnconfigure(1, weight=1)
        ttk.Label(rename_sub, text="前缀:").grid(row=0, column=0, sticky=tk.W, padx=(0, 4))
        self.var_rename_prefix = tk.StringVar(value=_sanitize_rename_prefix(self.prefs.get('rename_prefix', 'p')))
        self.entry_rename_prefix = ttk.Entry(rename_sub, textvariable=self.var_rename_prefix, width=8)
        self.entry_rename_prefix.grid(row=0, column=1, sticky=tk.W, padx=(0, 8))
        self.btn_preview_rename = ttk.Button(
            rename_sub,
            text="🔍 预览重命名",
            command=self.preview_rename_plan,
            style="Compact.TButton"
        )
        self.btn_preview_rename.grid(row=0, column=2, sticky=tk.E)

        self._managed_widgets.extend([
            self.combo_conv, self.rb_conv_lossless, self.combo_conv_lossless_level,
            self.rb_conv_qlty, self.sp_conv_qlty, self.chk_conv_keep_smaller,
            self.chk_conv_auto_grayscale, self.chk_conv_progressive_jpeg,
            self.sp_jpeg_qlty, self.sp_webp_qlty,
            chk_keep_smaller, chk_auto_grayscale, chk_progressive_jpeg,
            self.rb_scale_percent, self.sp_scale_percent, self.rb_scale_width, self.sp_scale_width,
            self.rb_scale_height, self.sp_scale_height, self.rb_scale_max_edge, self.sp_scale_max_edge,
            self.chk_no_upscale, self.chk_depth_cmp, self.combo_adv_lossless,
            chk_strip_meta, chk_batch_rename, self.entry_rename_prefix, self.btn_preview_rename
        ])

    def _set_ui_enabled(self, enabled=True):
        self._ui_disabled = not enabled
        tk_state = tk.NORMAL if enabled else tk.DISABLED

        for widget in self._managed_widgets:
            try:
                if isinstance(widget, ttk.Combobox):
                    widget.config(state="readonly" if enabled else "disabled")
                elif isinstance(widget, ttk.Spinbox):
                    widget.config(state="normal" if enabled else "disabled")
                elif hasattr(widget, 'config'):
                    widget.config(state=tk_state)
            except Exception:
                pass

        if not enabled:
            self.btn_run.config(state=tk.DISABLED)
        else:
            self.update_states()

    def update_states(self):
        if self._ui_disabled:
            return

        if self._is_panel_open('panel_conv'):
            target = self.combo_conv.get()
            self.chk_conv_keep_smaller.state(['!disabled'])
            if target == "JPEG":
                self.var_conv_type.set("quality")
                self.rb_conv_lossless.state(['disabled'])
                self.rb_conv_qlty.state(['!disabled'])
                self.combo_conv_lossless_level.config(state="disabled")
                self.sp_conv_qlty.config(state="normal", to=95)
                self.chk_conv_auto_grayscale.state(['!disabled'])
                self.chk_conv_progressive_jpeg.state(['!disabled'])
                try:
                    if int(self.sp_conv_qlty.get().strip()) > 95:
                        self.sp_conv_qlty.set(95)
                except Exception:
                    pass
            elif target == "PNG":
                self.var_conv_type.set("lossless")
                self.rb_conv_lossless.state(['!disabled'])
                self.rb_conv_qlty.state(['disabled'])
                self.combo_conv_lossless_level.config(state="readonly")
                self.sp_conv_qlty.config(state="disabled")
                self.chk_conv_auto_grayscale.state(['disabled'])
                self.chk_conv_progressive_jpeg.state(['disabled'])
            else:  # WEBP
                self.rb_conv_lossless.state(['!disabled'])
                self.rb_conv_qlty.state(['!disabled'])
                self.sp_conv_qlty.config(to=100)
                self.chk_conv_progressive_jpeg.state(['disabled'])
                if self.var_conv_type.get() == "lossless":
                    self.combo_conv_lossless_level.config(state="readonly")
                    self.sp_conv_qlty.config(state="disabled")
                    self.chk_conv_auto_grayscale.state(['disabled'])
                else:
                    self.combo_conv_lossless_level.config(state="disabled")
                    self.sp_conv_qlty.config(state="normal")
                    self.chk_conv_auto_grayscale.state(['!disabled'])
        else:
            self.rb_conv_lossless.state(['disabled'])
            self.rb_conv_qlty.state(['disabled'])
            self.combo_conv_lossless_level.config(state="disabled")
            self.sp_conv_qlty.config(state="disabled")
            self.chk_conv_keep_smaller.state(['disabled'])
            self.chk_conv_auto_grayscale.state(['disabled'])
            self.chk_conv_progressive_jpeg.state(['disabled'])

        if self._is_panel_open('panel_scale'):
            stype = self.var_scale_type.get()
            self.sp_scale_percent.config(state="normal" if stype == "percent" else "disabled")
            self.sp_scale_width.config(state="normal" if stype == "width" else "disabled")
            self.sp_scale_height.config(state="normal" if stype == "height" else "disabled")
            self.sp_scale_max_edge.config(state="normal" if stype == "max_edge" else "disabled")
            if stype == "percent":
                self.chk_no_upscale.state(['disabled'])
            else:
                self.chk_no_upscale.state(['!disabled'])
        else:
            self.sp_scale_percent.config(state="disabled")
            self.sp_scale_width.config(state="disabled")
            self.sp_scale_height.config(state="disabled")
            self.sp_scale_max_edge.config(state="disabled")
            self.chk_no_upscale.state(['disabled'])

        rename_enabled = self._is_panel_open('panel_meta') and self.var_batch_rename.get()
        self.entry_rename_prefix.config(state="normal" if rename_enabled else "disabled")
        self.btn_preview_rename.config(state=tk.NORMAL if rename_enabled else tk.DISABLED)

        self.check_run_state()

    def _has_active_features(self):
        meta_open = self._is_panel_open('panel_meta')
        return (
            self._is_panel_open('panel_conv')
            or self._is_panel_open('panel_qlty')
            or self._is_panel_open('panel_scale')
            or self._is_panel_open('panel_adv')
            or (meta_open and (self.var_strip_meta.get() or self.var_batch_rename.get()))
            or any(img['rotate'] != 0 for img in self.images if img['selected'])
        )

    def check_run_state(self):
        if not hasattr(self, 'btn_run') or self._ui_disabled:
            return

        has_selected_imgs = any(img['selected'] for img in self.images)
        self.btn_run.config(state=tk.NORMAL if (has_selected_imgs and self._has_active_features()) else tk.DISABLED)

    def toggle_sort(self, col):
        """点击表头切换多列排序：降序 -> 升序 -> 原始顺序"""
        if self._ui_disabled:
            return
        if self._sort_col != col:
            self._sort_col = col
            self._sort_order = 'desc'
        elif self._sort_order == 'desc':
            self._sort_order = 'asc'
        else:
            self._sort_col = None
            self._sort_order = None

        self._size_sort_order = self._sort_order if self._sort_col == 'Size' else None
        for c, base_title in self._col_titles.items():
            if c == self._sort_col and self._sort_order == 'desc':
                self.tree.heading(c, text=f"{base_title} ▼")
            elif c == self._sort_col and self._sort_order == 'asc':
                self.tree.heading(c, text=f"{base_title} ▲")
            else:
                self.tree.heading(c, text=base_title)
        self.refresh_tree(reorder_only=True)

    def toggle_size_sort(self):
        """兼容入口：点击体积表头切换排序"""
        self.toggle_sort('Size')

    def _get_small_threshold_bytes(self):
        try:
            kb = max(0, int(self.sp_small_kb.get().strip()))
            return kb * 1024
        except Exception:
            return SMALL_FILE_THRESHOLD_BYTES

    def _update_status_bar(self, visible_count=None):
        if not hasattr(self, 'lbl_status'):
            return
        self._ensure_image_caches()
        total_cnt = len(self.images)
        if visible_count is None:
            visible_count = len(self.tree.get_children())
        sel_cnt = 0
        sel_bytes = 0
        for img in self.images:
            if img['selected']:
                sel_cnt += 1
                sel_bytes += img['size']
        cover_cnt = self._cached_cover_cnt
        anim_cnt = self._cached_anim_cnt
        trans_cnt = self._cached_trans_cnt
        extra = []
        if cover_cnt:
            extra.append(f"封面 {cover_cnt}")
        if anim_cnt:
            extra.append(f"动图 {anim_cnt}")
        if trans_cnt:
            extra.append(f"透明 {trans_cnt}")
        extra_str = f" · {' / '.join(extra)}" if extra else ""
        self.lbl_status.config(
            text=f"共 {total_cnt} 张（显示 {visible_count} 张{extra_str}）   |   已选 {sel_cnt} 张 · {format_bytes(sel_bytes)}"
        )

    def _sort_visible_pairs(self, visible_items):
        if self._sort_col and self._sort_order in ('desc', 'asc'):
            rev = (self._sort_order == 'desc')
            if self._sort_col == 'Size':
                visible_items.sort(key=lambda pair: pair[1]['size'], reverse=rev)
            elif self._sort_col == 'Resolution':
                visible_items.sort(key=lambda pair: (pair[1].get('width', 0) * pair[1].get('height', 0), pair[1].get('width', 0)), reverse=rev)
            elif self._sort_col == 'Name':
                visible_items.sort(key=lambda pair: (pair[1].get('_fn_low', pair[1]['filename'].lower()), pair[1].get('_href_low', pair[1]['href'].lower())), reverse=rev)
            elif self._sort_col == 'Format':
                visible_items.sort(key=lambda pair: (pair[1]['format'], pair[1].get('_fn_low', pair[1]['filename'].lower())), reverse=rev)

    def refresh_tree(self, reorder_only=False):
        self._ensure_image_caches()
        if reorder_only:
            cur_iids = self.tree.get_children()
            if cur_iids:
                try:
                    visible_items = [(int(iid), self.images[int(iid)]) for iid in cur_iids]
                except (ValueError, IndexError):
                    visible_items = None
                if visible_items is not None:
                    if self._sort_col and self._sort_order in ('desc', 'asc'):
                        self._sort_visible_pairs(visible_items)
                    else:
                        visible_items.sort(key=lambda pair: pair[0])
                    for display_idx, (idx, _img) in enumerate(visible_items):
                        iid = str(idx)
                        self.tree.move(iid, '', display_idx)
                        stripe_tag = 'even' if display_idx % 2 == 0 else 'odd'
                        self.tree.item(iid, tags=(iid, stripe_tag))
                    self._update_status_bar(visible_count=len(visible_items))
                    return

        self._is_refreshing = True
        self.tree.delete(*self.tree.get_children())

        allowed_exts = set()
        if self.var_jpg.get():
            allowed_exts.update(('JPG', 'JPEG'))
        if self.var_png.get():
            allowed_exts.add('PNG')
        if self.var_webp.get():
            allowed_exts.add('WEBP')

        known_exts = {'JPG', 'JPEG', 'PNG', 'WEBP'}
        allow_other = self.var_other.get()
        filter_small = self.var_filter_small.get()
        small_threshold = self._get_small_threshold_bytes()
        protect_cover = self.var_protect_cover.get()
        protect_transparent = self.var_protect_transparent.get()
        search_kw = self.var_search.get().strip().lower() if hasattr(self, 'var_search') else ""
        name_counts = self._name_counts

        visible_items = []
        for idx, img in enumerate(self.images):
            if protect_cover and img.get('is_cover'):
                img['selected'] = False
                continue
            if protect_transparent and img.get('has_transparency'):
                img['selected'] = False
                continue
            if filter_small and img['size'] < small_threshold:
                img['selected'] = False
                continue
            if img['format'] in known_exts:
                if img['format'] not in allowed_exts:
                    img['selected'] = False
                    continue
            elif not allow_other:
                img['selected'] = False
                continue
            if search_kw and (search_kw not in img['_fn_low'] and search_kw not in img['_href_low']):
                img['selected'] = False
                continue
            visible_items.append((idx, img))

        self._sort_visible_pairs(visible_items)

        to_select = []
        for display_idx, (idx, img) in enumerate(visible_items):
            disp_name = img['href'] if name_counts.get(img['_fn_low'], 0) > 1 else img['filename']
            res_str = img['_res_str']
            size_str = img['_size_str']
            status_str = self._format_status_badges(img)
            iid = str(idx)
            stripe_tag = 'even' if display_idx % 2 == 0 else 'odd'
            item = self.tree.insert(
                '', tk.END,
                iid=iid,
                values=(disp_name, img['format'], res_str, size_str, status_str),
                tags=(iid, stripe_tag)
            )
            if img['selected']:
                to_select.append(item)

        if to_select:
            self.tree.selection_set(to_select)

        self._is_refreshing = False
        self._update_status_bar(visible_count=len(visible_items))
        self.check_run_state()

    def on_tree_select(self, event):
        if getattr(self, '_is_refreshing', False) or self._ui_disabled:
            return

        selected_items = set(self.tree.selection())
        for item in self.tree.get_children():
            try:
                idx = int(item)
            except ValueError:
                idx = int(self.tree.item(item, 'tags')[0])
            self.images[idx]['selected'] = (item in selected_items)

        self._update_status_bar()
        self.check_run_state()

    def select_all(self):
        if self._ui_disabled:
            return
        children = self.tree.get_children()
        self._is_refreshing = True
        try:
            self.tree.selection_set(children)
            for item in children:
                try:
                    idx = int(item)
                except ValueError:
                    idx = int(self.tree.item(item, 'tags')[0])
                self.images[idx]['selected'] = True
        finally:
            self._is_refreshing = False
        self._update_status_bar(visible_count=len(children))
        self.check_run_state()

    def select_reverse(self):
        if self._ui_disabled:
            return
        children = self.tree.get_children()
        selected = set(self.tree.selection())
        new_selection = []
        self._is_refreshing = True
        try:
            for item in children:
                is_now_sel = (item not in selected)
                if is_now_sel:
                    new_selection.append(item)
                try:
                    idx = int(item)
                except ValueError:
                    idx = int(self.tree.item(item, 'tags')[0])
                self.images[idx]['selected'] = is_now_sel
            self.tree.selection_set(new_selection)
        finally:
            self._is_refreshing = False
        self._update_status_bar(visible_count=len(children))
        self.check_run_state()

    def apply_filter(self):
        if self._ui_disabled:
            return
        self.refresh_tree()

    def rotate_selected(self, angle):
        if self._ui_disabled:
            return
        sel_items = self.tree.selection()
        if not sel_items:
            return
        for item in sel_items:
            try:
                idx = int(item)
            except ValueError:
                idx = int(self.tree.item(item, 'tags')[0])
            img = self.images[idx]
            img['rotate'] = 0 if angle == 0 else (img['rotate'] + angle) % 360
            self.tree.set(item, 'Status', self._format_status_badges(img))
        self.check_run_state()

    def on_tree_double_click(self, event):
        if self._ui_disabled:
            return
        item = self.tree.identify_row(event.y)
        if not item:
            return
        try:
            idx = int(item)
        except ValueError:
            tags = self.tree.item(item, 'tags')
            if not tags:
                return
            idx = int(tags[0])
        if 0 <= idx < len(self.images):
            self.preview_image(self.images[idx])

    def _collect_current_opts(self):
        """收集当前右侧面板参数，供批处理执行与即时预览试压共用"""
        def sanitize_sp(widget, min_v, max_v, default_v):
            try:
                val = int(widget.get().strip())
                if not (min_v <= val <= max_v):
                    val = max(min_v, min(val, max_v))
                    widget.set(val)
                return val
            except Exception:
                widget.set(default_v)
                return default_v

        do_conv = self._is_panel_open('panel_conv')
        conv_target = self.combo_conv.get() if do_conv else None
        conv_qlty_max = 95 if conv_target == 'JPEG' else 100
        conv_qlty = sanitize_sp(self.sp_conv_qlty, 5, conv_qlty_max, 80)
        jpg_qlty = sanitize_sp(self.sp_jpeg_qlty, 5, 95, 80)
        webp_qlty = sanitize_sp(self.sp_webp_qlty, 5, 100, 80)
        scale_percent = sanitize_sp(self.sp_scale_percent, 1, 500, 50)
        scale_width = sanitize_sp(self.sp_scale_width, 1, 10000, 800)
        scale_height = sanitize_sp(self.sp_scale_height, 1, 10000, 800)
        scale_max_edge = sanitize_sp(self.sp_scale_max_edge, 1, 10000, 1600)

        try:
            adv_lossless_lvl = int(self.combo_adv_lossless.get().replace("级", ""))
        except ValueError:
            adv_lossless_lvl = 2

        try:
            conv_lossless_lvl = int(self.combo_conv_lossless_level.get().replace("级", ""))
        except ValueError:
            conv_lossless_lvl = 2

        do_qlty = self._is_panel_open('panel_qlty')
        do_adv = self._is_panel_open('panel_adv')
        meta_open = self._is_panel_open('panel_meta')
        scale_type = self.var_scale_type.get()
        rename_prefix = _sanitize_rename_prefix(self.var_rename_prefix.get())
        if self.var_rename_prefix.get() != rename_prefix:
            self.var_rename_prefix.set(rename_prefix)

        return {
            'do_conv': do_conv,
            'conv_target': conv_target,
            'conv_type': self.var_conv_type.get(),
            'conv_qlty': conv_qlty,
            'conv_lossless_level': conv_lossless_lvl,
            'conv_keep_smaller': bool(do_conv and self.var_conv_keep_smaller.get()),

            'do_qlty': do_qlty,
            'jpg_qlty': jpg_qlty,
            'webp_qlty': webp_qlty,
            'keep_smaller': self.var_keep_smaller.get(),
            'auto_grayscale': bool(
                (do_qlty and self.var_auto_grayscale.get())
                or (do_conv and self.var_conv_type.get() == 'quality' and self.var_conv_auto_grayscale.get())
            ),
            'progressive_jpeg': bool(
                (do_qlty and self.var_progressive_jpeg.get())
                or (do_conv and conv_target == 'JPEG' and self.var_conv_progressive_jpeg.get())
            ),

            'do_scale': self._is_panel_open('panel_scale'),
            'scale_type': scale_type,
            'scale_percent': scale_percent,
            'scale_width': scale_width,
            'scale_height': scale_height,
            'scale_max_edge': scale_max_edge,
            'no_upscale': bool(self.var_no_upscale.get()) if scale_type != 'percent' else False,

            'do_depth': bool(do_adv and self.var_colordepth_cmp.get()),
            'do_lossless': do_adv,
            'lossless_level': adv_lossless_lvl,

            'strip_meta': meta_open and self.var_strip_meta.get(),
            'batch_rename': meta_open and self.var_batch_rename.get(),
            'rename_prefix': rename_prefix,
        }

    def preview_image(self, img_info):
        """
        非模态可复用图片对比预览窗：
        - 异步后台解码原图与 ICC/CMYK 烘焙，双击大图立即弹出窗口不卡死主界面；
        - 缓存左右图 PhotoImage，支持「适应窗口」与「1:1 原尺寸细节（预缓存+帧合并同步平移）」瞬切；
        - 双击左侧另一张图片自动复用同一预览窗刷新，批处理启动或关闭插件时自动清理。
        """
        if self.bk is None or self._ui_disabled:
            return

        try:
            raw_data = self.bk.readfile(img_info['id'])
            if not raw_data:
                return

            # 复用前先平滑关闭旧预览窗（避免孤儿轮询与多窗堆叠）
            old_ctrl = getattr(self, '_preview_controller', None)
            prev_geom = None
            if old_ctrl is not None and callable(old_ctrl.get('close')):
                try:
                    if self._preview_win is not None and self._preview_win.winfo_exists():
                        prev_geom = (self._preview_win.winfo_x(), self._preview_win.winfo_y())
                except Exception:
                    pass
                try:
                    old_ctrl['close']()
                except Exception:
                    pass

            shown_rotate = img_info.get('rotate', 0) % 360
            init_w = img_info.get('width', 0) or 0
            init_h = img_info.get('height', 0) or 0
            if shown_rotate in (90, 270) and init_w > 0 and init_h > 0:
                init_w, init_h = init_h, init_w
            orig_bytes = len(raw_data)

            win = tk.Toplevel(self.root)
            win.title(f"图片预览对比 - {img_info['filename']}")
            win.configure(background=self.theme['bg'])
            win.transient(self.root)
            self._preview_win = win

            def _prep_tk_img(pil_img, max_w, max_h, one_to_one=False):
                if pil_img.mode in ('LA', 'PA') or (pil_img.mode in ('RGB', 'L', 'P') and _image_has_transparency(pil_img)):
                    src = pil_img.convert('RGBA')
                elif pil_img.mode == 'LAB':
                    src = convert_lab_to_rgb(pil_img)
                elif pil_img.mode not in ('1', 'L', 'P', 'RGB', 'RGBA'):
                    try:
                        src = pil_img.convert('RGB')
                    except Exception:
                        src = pil_img.convert('RGBA')
                else:
                    src = pil_img
                w, h = src.size
                cap = 4096 if one_to_one else max(max_w, max_h)
                if one_to_one:
                    scale = min(1.0, cap / float(w) if w > 0 else 1.0, cap / float(h) if h > 0 else 1.0)
                else:
                    scale = min(1.0, max_w / float(w) if w > 0 else 1.0, max_h / float(h) if h > 0 else 1.0)
                pw, ph = max(1, int(w * scale)), max(1, int(h * scale))
                if (pw, ph) != (w, h):
                    if src.mode == 'P':
                        src = src.convert('RGBA' if _image_has_transparency(src) else 'RGB')
                    disp = src.resize((pw, ph), get_resample_filter(w, h, pw, ph))
                else:
                    disp = src
                return ImageTk.PhotoImage(disp), (pw, ph), (one_to_one and scale < 1.0)

            main_f = ttk.Frame(win, padding=12)
            main_f.pack(fill=tk.BOTH, expand=True)

            # 顶部模式切换栏（复用主窗唯一的 _var_preview_zoom，避免每次开窗新建局部 StringVar 落入循环 GC 跨线程析构）
            top_bar = ttk.Frame(main_f)
            top_bar.pack(fill=tk.X, pady=(0, 8))
            if self._var_preview_zoom is None:
                self._var_preview_zoom = tk.StringVar(master=self.root, value="fit")
            else:
                self._var_preview_zoom.set("fit")
            var_zoom_mode = self._var_preview_zoom
            ttk.Label(top_bar, text="显示模式:", font=(self.os_font, 9, "bold")).pack(side=tk.LEFT, padx=(0, 6))
            rb_fit = ttk.Radiobutton(top_bar, text="适应窗口", variable=var_zoom_mode, value="fit")
            rb_fit.pack(side=tk.LEFT, padx=4)
            rb_100 = ttk.Radiobutton(top_bar, text="1:1 原尺寸细节 (拖拽双图同步平移)", variable=var_zoom_mode, value="100")
            rb_100.pack(side=tk.LEFT, padx=4)
            ttk.Label(
                top_bar,
                text="提示：无需关窗，可直接调整主窗口右侧参数后点击「试压对比」",
                font=(self.os_font, 9),
                foreground=self.theme['fg_muted']
            ).pack(side=tk.RIGHT)

            img_container = ttk.Frame(main_f)
            img_container.pack(fill=tk.BOTH, expand=True, pady=(0, 8))

            img_block = ttk.Frame(img_container)
            img_block.pack(anchor=tk.CENTER, expand=True)

            canvas_bg = self.theme['surface']
            left_box = ttk.Frame(img_block)
            left_box.pack(side=tk.LEFT, padx=6, anchor=tk.N)
            lbl_left_title = ttk.Label(left_box, text="原图", font=(self.os_font, 9, "bold"))
            lbl_left_title.pack(pady=(0, 4))
            canvas_orig = tk.Canvas(left_box, bg=canvas_bg, highlightthickness=1, highlightbackground=self.theme['border'])
            canvas_orig.pack()

            right_box = ttk.Frame(img_block)
            lbl_right_title = ttk.Label(right_box, text="压缩后预览", font=(self.os_font, 9, "bold"), foreground=self.theme['panel_active'])
            lbl_right_title.pack(pady=(0, 4))
            canvas_cmp = tk.Canvas(right_box, bg=canvas_bg, highlightthickness=1, highlightbackground=self.theme['border'])
            canvas_cmp.pack()

            badges = []
            if img_info.get('is_cover'):
                badges.append("封面")
            if img_info.get('is_animated'):
                badges.append("动图")
            if img_info.get('has_transparency'):
                badges.append("透明")
            badge_suffix = f"   |   标记: {'/'.join(badges)}" if badges else ""
            res_init_str = f"{init_w} × {init_h} px" if (init_w > 0 and init_h > 0) else "解析中..."
            info_str = f"文件名: {img_info['filename']}   |   分辨率: {res_init_str}   |   体积: {format_bytes(orig_bytes)}   |   格式: {img_info['format']}{badge_suffix}"
            lbl_info = ttk.Label(main_f, text=info_str, font=(self.os_font, 9), foreground=self.theme['fg_muted'])
            lbl_info.pack(pady=(0, 4))

            lbl_cmp_stat = ttk.Label(main_f, text="⏳ 正在后台解码原图，请稍候...", font=(self.os_font, 9, "bold"), foreground=self.theme['panel_active'])
            lbl_cmp_stat.pack(pady=(0, 8))

            compare_state = {
                'busy': False,
                'loading_base': True,
                'closed': False,
                'load_job': None,
                'poll_job': None,
                'drag_jobs': [],
                'unrotated_base_img': None,
                'cmp_img': None,
                'photo_orig': None,
                'photo_cmp': None,
                'orig_photo_cache': {},
                'cmp_photo_cache': {},
                'base_img': None,
                'shown_rotate': shown_rotate,
                'orig_size': (init_w, init_h),
            }
            load_q = queue.Queue()
            cmp_q = queue.Queue()

            def _render_canvases():
                if compare_state['closed'] or not win.winfo_exists() or compare_state['base_img'] is None:
                    return
                one_to_one = (var_zoom_mode.get() == "100")
                has_cmp = compare_state['cmp_img'] is not None
                vp_w = 480 if has_cmp else 760
                vp_h = 460 if has_cmp else 520

                orig_key = (one_to_one, vp_w, vp_h, compare_state['shown_rotate'])
                cached_orig = compare_state['orig_photo_cache'].get(orig_key)
                if cached_orig is None:
                    cached_orig = _prep_tk_img(compare_state['base_img'], vp_w, vp_h, one_to_one=one_to_one)
                    compare_state['orig_photo_cache'][orig_key] = cached_orig
                p_orig, (ow, oh), orig_capped = cached_orig
                compare_state['photo_orig'] = p_orig
                cw_l = vp_w if one_to_one else ow
                ch_l = vp_h if one_to_one else oh
                canvas_orig.config(width=cw_l, height=ch_l, cursor="fleur" if one_to_one else "")
                canvas_orig.delete("all")
                ox = max(0, (cw_l - ow) // 2)
                oy = max(0, (ch_l - oh) // 2)
                canvas_orig.create_image(ox, oy, anchor=tk.NW, image=p_orig)
                sr_l = (max(cw_l, ow), max(ch_l, oh))
                canvas_orig.configure(scrollregion=(0, 0, sr_l[0], sr_l[1]))
                canvas_orig._sr_size = sr_l
                if one_to_one:
                    canvas_orig.xview_moveto(0.0)
                    canvas_orig.yview_moveto(0.0)

                cmp_capped = False
                if has_cmp:
                    cmp_key = (one_to_one, vp_w, vp_h)
                    cached_cmp = compare_state['cmp_photo_cache'].get(cmp_key)
                    if cached_cmp is None:
                        cached_cmp = _prep_tk_img(compare_state['cmp_img'], vp_w, vp_h, one_to_one=one_to_one)
                        compare_state['cmp_photo_cache'][cmp_key] = cached_cmp
                    p_cmp, (rw, rh), cmp_capped = cached_cmp
                    compare_state['photo_cmp'] = p_cmp
                    cw_r = vp_w if one_to_one else rw
                    ch_r = vp_h if one_to_one else rh
                    canvas_cmp.config(width=cw_r, height=ch_r, cursor="fleur" if one_to_one else "")
                    canvas_cmp.delete("all")
                    rx = max(0, (cw_r - rw) // 2)
                    ry = max(0, (ch_r - rh) // 2)
                    canvas_cmp.create_image(rx, ry, anchor=tk.NW, image=p_cmp)
                    sr_r = (max(cw_r, rw), max(ch_r, rh))
                    canvas_cmp.configure(scrollregion=(0, 0, sr_r[0], sr_r[1]))
                    canvas_cmp._sr_size = sr_r
                    if one_to_one:
                        canvas_cmp.xview_moveto(0.0)
                        canvas_cmp.yview_moveto(0.0)
                    if not right_box.winfo_ismapped():
                        right_box.pack(side=tk.LEFT, padx=6, anchor=tk.N)
                else:
                    if right_box.winfo_ismapped():
                        right_box.pack_forget()

                cur_txt = lbl_cmp_stat.cget("text")
                cap_tag = "[1:1 预览已安全限幅至 4K]"
                if orig_capped or cmp_capped:
                    if cap_tag not in cur_txt:
                        sep = "  " if cur_txt else ""
                        lbl_cmp_stat.config(text=f"{cur_txt}{sep}{cap_tag}")
                elif cap_tag in cur_txt:
                    lbl_cmp_stat.config(text=cur_txt.replace(f"  {cap_tag}", "").replace(cap_tag, "").strip())
                _clamp_win_on_screen()

            def _clamp_win_on_screen():
                try:
                    win.update_idletasks()
                    sw_p = win.winfo_screenwidth()
                    sh_p = win.winfo_screenheight()
                    ww = win.winfo_reqwidth()
                    wh = win.winfo_reqheight()
                    wx = win.winfo_x()
                    wy = win.winfo_y()
                    nx = max(0, min(wx, max(0, sw_p - ww - 16)))
                    ny = max(0, min(wy, max(0, sh_p - wh - 40)))
                    if (nx, ny) != (wx, wy):
                        win.geometry(f"+{nx}+{ny}")
                except Exception:
                    pass

            def _bind_sync_drag(src_canvas, dst_canvas):
                drag_st = {
                    'active': False, 'x': 0, 'y': 0, 'x0': 0.0, 'y0': 0.0,
                    'sr_w': 1, 'sr_h': 1, 'max_fx': 0.0, 'max_fy': 0.0,
                    'dst_max_fx': 0.0, 'dst_max_fy': 0.0, 'has_cmp': False,
                    'pending_ev': None, 'job': None,
                }

                def _apply_drag():
                    drag_st['job'] = None
                    ev_xy = drag_st['pending_ev']
                    if ev_xy is None or compare_state['closed'] or not src_canvas.winfo_exists():
                        return
                    drag_st['pending_ev'] = None
                    cur_x, cur_y = ev_xy
                    max_fx = drag_st['max_fx']
                    max_fy = drag_st['max_fy']
                    new_x0 = max(0.0, min(max_fx, drag_st['x0'] - (cur_x - drag_st['x']) / float(drag_st['sr_w'])))
                    new_y0 = max(0.0, min(max_fy, drag_st['y0'] - (cur_y - drag_st['y']) / float(drag_st['sr_h'])))
                    src_canvas.xview_moveto(new_x0)
                    src_canvas.yview_moveto(new_y0)
                    if drag_st['has_cmp']:
                        norm_x = (new_x0 / max_fx) if max_fx > 1e-6 else 0.0
                        norm_y = (new_y0 / max_fy) if max_fy > 1e-6 else 0.0
                        dst_canvas.xview_moveto(norm_x * drag_st['dst_max_fx'])
                        dst_canvas.yview_moveto(norm_y * drag_st['dst_max_fy'])

                def _on_press(ev):
                    if var_zoom_mode.get() != "100" or compare_state['base_img'] is None:
                        return
                    drag_st['active'] = True
                    drag_st['x'] = ev.x
                    drag_st['y'] = ev.y
                    sx0, sx1 = src_canvas.xview()
                    sy0, sy1 = src_canvas.yview()
                    drag_st['x0'] = sx0
                    drag_st['y0'] = sy0
                    sr_w, sr_h = getattr(src_canvas, '_sr_size', (1, 1))
                    drag_st['sr_w'] = max(1, sr_w)
                    drag_st['sr_h'] = max(1, sr_h)
                    drag_st['max_fx'] = max(0.0, 1.0 - (sx1 - sx0))
                    drag_st['max_fy'] = max(0.0, 1.0 - (sy1 - sy0))
                    has_cmp = compare_state['cmp_img'] is not None
                    drag_st['has_cmp'] = has_cmp
                    if has_cmp:
                        dx0, dx1 = dst_canvas.xview()
                        dy0, dy1 = dst_canvas.yview()
                        drag_st['dst_max_fx'] = max(0.0, 1.0 - (dx1 - dx0))
                        drag_st['dst_max_fy'] = max(0.0, 1.0 - (dy1 - dy0))

                def _on_drag(ev):
                    if not drag_st['active'] or var_zoom_mode.get() != "100":
                        return
                    drag_st['pending_ev'] = (ev.x, ev.y)
                    if drag_st['job'] is None and not compare_state['closed']:
                        drag_st['job'] = win.after(12, _apply_drag)

                def _on_release(_ev):
                    if not drag_st['active']:
                        return
                    drag_st['active'] = False
                    if drag_st['job'] is not None:
                        try:
                            win.after_cancel(drag_st['job'])
                        except Exception:
                            pass
                        drag_st['job'] = None
                    _apply_drag()

                src_canvas.bind("<ButtonPress-1>", _on_press)
                src_canvas.bind("<B1-Motion>", _on_drag)
                src_canvas.bind("<ButtonRelease-1>", _on_release)
                compare_state['drag_jobs'].append(drag_st)

            _bind_sync_drag(canvas_orig, canvas_cmp)
            _bind_sync_drag(canvas_cmp, canvas_orig)
            rb_fit.config(command=_render_canvases)
            rb_100.config(command=_render_canvases)

            def _center_win(initial=False):
                win.update_idletasks()
                if initial and prev_geom is not None:
                    win.geometry(f"+{max(0, prev_geom[0])}+{max(0, prev_geom[1])}")
                    return
                ww = max(win.winfo_width(), win.winfo_reqwidth())
                wh = max(win.winfo_height(), win.winfo_reqheight())
                sw_p = max(800, win.winfo_screenwidth() or 1280)
                sh_p = max(600, win.winfo_screenheight() or 800)
                center_x = self.root.winfo_x() + (self.root.winfo_width() - ww) // 2
                center_y = self.root.winfo_y() + (self.root.winfo_height() - wh) // 2
                center_x = max(0, min(center_x, max(0, sw_p - ww - 16)))
                center_y = max(0, min(center_y, max(0, sh_p - wh - 40)))
                win.geometry(f"+{center_x}+{center_y}")

            poll_ref = [None]
            load_poll_ref = [None]

            def _close_preview(event=None):
                compare_state['closed'] = True
                poll_ref[0] = None
                load_poll_ref[0] = None
                for job_key in ('load_job', 'poll_job'):
                    if compare_state[job_key] is not None:
                        try:
                            win.after_cancel(compare_state[job_key])
                        except Exception:
                            pass
                        compare_state[job_key] = None
                for dst in compare_state['drag_jobs']:
                    if dst.get('job') is not None:
                        try:
                            win.after_cancel(dst['job'])
                        except Exception:
                            pass
                        dst['job'] = None
                compare_state['drag_jobs'].clear()
                compare_state['unrotated_base_img'] = None
                compare_state['base_img'] = None
                compare_state['cmp_img'] = None
                compare_state['photo_orig'] = None
                compare_state['photo_cmp'] = None
                compare_state['orig_photo_cache'].clear()
                compare_state['cmp_photo_cache'].clear()
                if getattr(self, '_preview_win', None) is win:
                    self._preview_win = None
                    self._preview_controller = None
                # 在主线程主动解除控件回调/变量引用环，防止 Tk 对象延迟至 Worker 线程 GC 析构
                for w_clean in (rb_fit, rb_100):
                    try:
                        w_clean.config(command="", variable="")
                    except Exception:
                        pass
                for c_clean in (canvas_orig, canvas_cmp):
                    try:
                        c_clean.unbind("<ButtonPress-1>")
                        c_clean.unbind("<B1-Motion>")
                        c_clean.unbind("<ButtonRelease-1>")
                        c_clean.delete("all")
                    except Exception:
                        pass
                try:
                    btn_compare.config(command="")
                    win.unbind('<Escape>')
                    win.protocol("WM_DELETE_WINDOW", "")
                except Exception:
                    pass
                try:
                    win.destroy()
                except Exception:
                    pass

            self._preview_controller = {'close': _close_preview}

            def _poll_compare():
                compare_state['poll_job'] = None
                if compare_state['closed'] or not win.winfo_exists():
                    return
                try:
                    ok, payload = cmp_q.get_nowait()
                except queue.Empty:
                    nxt = poll_ref[0]
                    if nxt is not None:
                        compare_state['poll_job'] = win.after(40, nxt)
                    return

                compare_state['busy'] = False
                btn_compare.config(state=tk.NORMAL, text="⚡ 按当前参数试压对比")

                if not ok:
                    lbl_cmp_stat.config(text="")
                    messagebox.showerror("试压预览失败", f"试压计算异常: {payload}", parent=win)
                    return

                cmp_img, new_bytes, target_fmt, status, img_warnings = payload
                if cmp_img is None:
                    compare_state['cmp_img'] = None
                    _render_canvases()
                    if status == 'kept_original':
                        lbl_cmp_stat.config(text="防体积膨胀保护已触发：压缩/转换后未变小，将保留原图。")
                    elif status == 'skipped_animated':
                        lbl_cmp_stat.config(text="检测到动图，将自动跳过以保留动画帧。")
                    else:
                        lbl_cmp_stat.config(text="当前右侧参数未触发重编码（请先展开所需功能栏）。")
                    return

                compare_state['cmp_img'] = cmp_img
                compare_state['cmp_photo_cache'].clear()
                cmp_w, cmp_h = cmp_img.size
                diff = orig_bytes - new_bytes
                pct = (diff / float(orig_bytes) * 100.0) if orig_bytes > 0 else 0.0

                cur_ow, cur_oh = compare_state['orig_size']
                lbl_left_title.config(text=f"原图 ({cur_ow}×{cur_oh} · {format_bytes(orig_bytes)})")
                lbl_right_title.config(text=f"压缩后 {target_fmt} ({cmp_w}×{cmp_h} · {format_bytes(new_bytes)})")

                notes = []
                if status == 'encoded_lossy_meta_fallback':
                    notes.append("无法无损剥离该 JPEG 元数据，已采用有损重编码")
                if 'cmyk_icc_fallback' in img_warnings:
                    notes.append("CMYK ICC 无效，已回退普通 RGB 转换")
                if 'webp_exact_fallback' in img_warnings:
                    notes.append("Pillow < 9.4.0 不支持 WebP exact，已回退标准无损")
                if 'jpeg_exif_too_long' in img_warnings:
                    notes.append("EXIF 超过 JPEG 64KB 段上限，已裁剪超大私有块或省略")
                note_str = f"   [注意：{'；'.join(notes)}]" if notes else ""
                if diff >= 0:
                    lbl_cmp_stat.config(text=f"对比结果：{format_bytes(orig_bytes)} → {format_bytes(new_bytes)}   |   节省 {format_bytes(diff)} (-{pct:.1f}%){note_str}")
                else:
                    lbl_cmp_stat.config(text=f"对比结果：{format_bytes(orig_bytes)} → {format_bytes(new_bytes)}   |   增加 {format_bytes(-diff)} (+{-pct:.1f}%){note_str}")
                _render_canvases()

            poll_ref[0] = _poll_compare

            def _run_compare():
                if compare_state['busy'] or compare_state['closed'] or compare_state['loading_base'] or compare_state['unrotated_base_img'] is None:
                    return
                try:
                    opts = self._collect_current_opts()
                except Exception as opt_err:
                    messagebox.showerror("试压预览失败", f"读取参数异常: {opt_err}", parent=win)
                    return

                img_info_snap = dict(img_info)
                cur_rot = img_info_snap.get('rotate', 0) % 360
                if cur_rot != compare_state['shown_rotate']:
                    compare_state['shown_rotate'] = cur_rot
                    compare_state['base_img'] = _rotate_image_preserve_info(compare_state['unrotated_base_img'], cur_rot)
                    cur_ow, cur_oh = compare_state['base_img'].size
                    compare_state['orig_size'] = (cur_ow, cur_oh)
                    lbl_info.config(
                        text=f"文件名: {img_info['filename']}   |   分辨率: {cur_ow} × {cur_oh} px   |   体积: {format_bytes(orig_bytes)}   |   格式: {img_info['format']}{badge_suffix}"
                    )
                    lbl_left_title.config(text=f"原图 ({cur_ow}×{cur_oh} · {format_bytes(orig_bytes)})")
                compare_state['busy'] = True
                btn_compare.config(state=tk.DISABLED, text="⏳ 试压计算中...")
                lbl_cmp_stat.config(text="正在按当前参数试压计算，请稍候...")

                threading.Thread(
                    target=_worker_preview_compare,
                    args=(img_info_snap, opts, raw_data, cmp_q),
                    daemon=True
                ).start()
                compare_state['poll_job'] = win.after(40, _poll_compare)

            def _poll_load_base():
                compare_state['load_job'] = None
                if compare_state['closed'] or not win.winfo_exists():
                    return
                try:
                    ok_l, payload_l = load_q.get_nowait()
                except queue.Empty:
                    nxt = load_poll_ref[0]
                    if nxt is not None:
                        compare_state['load_job'] = win.after(20, nxt)
                    return

                compare_state['loading_base'] = False
                if not ok_l:
                    lbl_cmp_stat.config(text=f"原图加载失败: {payload_l}")
                    messagebox.showerror("预览失败", f"无法加载并预览图片: {payload_l}", parent=win)
                    _close_preview()
                    return

                unrot = payload_l
                cur_rot = img_info.get('rotate', 0) % 360
                compare_state['unrotated_base_img'] = unrot
                compare_state['shown_rotate'] = cur_rot
                compare_state['base_img'] = _rotate_image_preserve_info(unrot, cur_rot)
                ow_real, oh_real = compare_state['base_img'].size
                compare_state['orig_size'] = (ow_real, oh_real)
                lbl_info.config(
                    text=f"文件名: {img_info['filename']}   |   分辨率: {ow_real} × {oh_real} px   |   体积: {format_bytes(orig_bytes)}   |   格式: {img_info['format']}{badge_suffix}"
                )
                lbl_cmp_stat.config(text="")
                btn_compare.config(state=tk.NORMAL)
                _render_canvases()
                _center_win(initial=True)

            load_poll_ref[0] = _poll_load_base

            btn_bar = ttk.Frame(main_f)
            btn_bar.pack()
            btn_compare = ttk.Button(btn_bar, text="⚡ 按当前参数试压对比", command=_run_compare, style="Accent.TButton", state=tk.DISABLED)
            btn_compare.pack(side=tk.LEFT, padx=(0, 10))
            ttk.Button(btn_bar, text="关 闭", command=_close_preview, width=10).pack(side=tk.LEFT)
            win.protocol("WM_DELETE_WINDOW", _close_preview)
            win.bind('<Escape>', _close_preview)

            canvas_orig.config(width=480, height=320)
            canvas_orig.create_text(240, 160, text="⏳ 正在解码原图...", fill=self.theme['fg_muted'], font=(self.os_font, 11))
            _center_win(initial=True)
            threading.Thread(
                target=_worker_load_preview_base,
                args=(raw_data, load_q),
                daemon=True
            ).start()
            compare_state['load_job'] = win.after(15, _poll_load_base)

        except Exception as e:
            messagebox.showerror("预览失败", f"无法加载并预览图片: {e}", parent=self.root)

    def preview_rename_plan(self):
        """后台异步执行重命名干跑预览，展示原路径、目标文件名、封面跳过及未引用/仅 CSS 引用提示"""
        if self._ui_disabled or self.bk is None:
            return
        selected_imgs = [img for img in self.images if img['selected']]
        if not selected_imgs:
            messagebox.showinfo("重命名预览", "请先在左侧列表选中至少一张图片。", parent=self.root)
            return

        old_rcloser = getattr(self, '_rename_preview_closer', None)
        if callable(old_rcloser):
            try:
                old_rcloser()
            except Exception:
                pass
        self._rename_preview_closer = None
        if self._rename_preview_win is not None:
            try:
                if self._rename_preview_win.winfo_exists():
                    self._rename_preview_win.destroy()
            except Exception:
                pass
            self._rename_preview_win = None

        opts = self._collect_current_opts()
        prefix = opts.get('rename_prefix', 'p')

        win = tk.Toplevel(self.root)
        win.title(f"批量重命名预览（前缀: {prefix}）")
        win.configure(background=self.theme['bg'])
        win_w = self._sc(760)
        win_h = self._sc(480)
        win.geometry(f"{win_w}x{win_h}")
        win.minsize(self._sc(600), self._sc(340))
        win.transient(self.root)
        self._rename_preview_win = win

        main_f = ttk.Frame(win, padding=12)
        main_f.pack(fill=tk.BOTH, expand=True)

        lbl_summary = ttk.Label(main_f, text="正在读取电子书内容并分析全书调用顺序，请稍候...", font=(self.os_font, 10, "bold"))
        lbl_summary.pack(anchor=tk.W, pady=(0, 8))

        tbl_frame = ttk.Frame(main_f)
        tbl_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 10))
        tbl_frame.rowconfigure(0, weight=1)
        tbl_frame.columnconfigure(0, weight=1)

        tv = ttk.Treeview(tbl_frame, columns=('Old', 'New', 'Note'), show='headings')
        tv.heading('Old', text='原文件')
        tv.column('Old', width=280, anchor='w')
        tv.heading('New', text='预计新文件名')
        tv.column('New', width=210, anchor='w')
        tv.heading('Note', text='状态说明')
        tv.column('Note', width=210, anchor='w')
        tv.tag_configure('even', background=self.theme['stripe_even'])
        tv.tag_configure('odd', background=self.theme['stripe_odd'])
        sb = ttk.Scrollbar(tbl_frame, orient=tk.VERTICAL, command=tv.yview)
        tv.configure(yscroll=sb.set)
        tv.grid(row=0, column=0, sticky='nsew')
        sb.grid(row=0, column=1, sticky='ns')

        state = {'closed': False, 'scan_job': None, 'poll': None, 'insert_job': None, 'cover_info': None}
        plan_q = queue.Queue()
        plan_poll_ref = [None]

        def _close_plan(_ev=None):
            state['closed'] = True
            plan_poll_ref[0] = None
            for job_k in ('scan_job', 'poll', 'insert_job'):
                if state[job_k] is not None:
                    try:
                        win.after_cancel(state[job_k])
                    except Exception:
                        pass
                    state[job_k] = None
            if self._rename_preview_win is win:
                self._rename_preview_win = None
                self._rename_preview_closer = None
            try:
                win.unbind('<Escape>')
                win.protocol("WM_DELETE_WINDOW", "")
                win.destroy()
            except Exception:
                pass

        self._rename_preview_closer = _close_plan
        ttk.Button(main_f, text="关 闭", command=_close_plan, width=12).pack(side=tk.RIGHT)
        win.protocol("WM_DELETE_WINDOW", _close_plan)
        win.bind('<Escape>', _close_plan)

        sel_snap = [dict(im) for im in selected_imgs]

        def _poll():
            state['poll'] = None
            if state['closed'] or not win.winfo_exists():
                return
            try:
                ok, payload = plan_q.get_nowait()
            except queue.Empty:
                nxt = plan_poll_ref[0]
                if nxt is not None:
                    state['poll'] = win.after(40, nxt)
                return
            if not ok:
                lbl_summary.config(text=f"重命名预览计算失败: {payload}")
                return
            stems, css_ref_hrefs, resolved_by_id = payload
            cover_hrefs, cover_ids, _, _ = state['cover_info']
            do_conv = bool(opts.get('do_conv'))
            conv_keep_smaller = bool(opts.get('conv_keep_smaller'))
            cnt_ren = cnt_cov = cnt_unchanged = cnt_skip = 0
            rows_to_insert = []
            for idx, im in enumerate(sel_snap):
                img_id = im['id']
                href_norm = normalize_bookpath(im['href'])
                is_anim = bool(im.get('is_animated'))
                if img_id in cover_ids or href_norm in cover_hrefs:
                    cnt_cov += 1
                    new_disp = "（保持原名）"
                    note = "封面受保护，跳过重命名"
                elif img_id in stems:
                    res_it = resolved_by_id.get(img_id)
                    if res_it is None:
                        cnt_unchanged += 1
                        new_disp = im['filename']
                        note = "当前文件名已符合顺序，无需变更"
                    else:
                        cnt_ren += 1
                        new_disp = res_it['new_basename']
                        if res_it.get('had_conflict'):
                            note = "目标名冲突，已自动追加序号"
                        elif do_conv and is_anim:
                            note = "动图保持原格式，按顺序重命名"
                        else:
                            note = "将按正文阅读顺序重命名"
                else:
                    cnt_skip += 1
                    new_disp = "（保持原名）"
                    if href_norm.lower() in css_ref_hrefs or normalize_bookpath(im.get('bookpath', '')).lower() in css_ref_hrefs:
                        note = "仅外部 CSS 引用，保留原名"
                    else:
                        note = "未在 HTML/SVG 正文中引用"
                tag = 'even' if idx % 2 == 0 else 'odd'
                rows_to_insert.append(((im['href'], new_disp, note), tag))
            conv_note = "（已开启转化防膨胀：未变小项将保留原扩展名）" if (do_conv and conv_keep_smaller) else ""
            unchanged_seg = f"  |  无需变更 {cnt_unchanged} 张" if cnt_unchanged else ""
            lbl_summary.config(
                text=f"选中 {len(sel_snap)} 张：预计重命名 {cnt_ren} 张{unchanged_seg}  |  封面跳过 {cnt_cov} 张  |  未引用保留 {cnt_skip} 张{conv_note}"
            )

            # 分片插入预览行，防止上千张图时阻塞弹窗渲染
            insert_cursor = [0]
            total_rows = len(rows_to_insert)

            def _insert_chunk():
                state['insert_job'] = None
                if state['closed'] or not win.winfo_exists():
                    return
                start_i = insert_cursor[0]
                end_i = min(total_rows, start_i + 120)
                for r_vals, r_tag in rows_to_insert[start_i:end_i]:
                    tv.insert('', tk.END, values=r_vals, tags=(r_tag,))
                insert_cursor[0] = end_i
                if end_i < total_rows and not state['closed']:
                    state['insert_job'] = win.after(1, _insert_chunk)

            _insert_chunk()

        plan_poll_ref[0] = _poll

        def _begin_scan():
            state['scan_job'] = None
            if state['closed'] or not win.winfo_exists():
                return
            try:
                cover_info = self._get_cover_hrefs_and_ids(strict=True)
                html_contents = self._get_html_and_svg_contents(strict=True)
                css_contents = self._get_css_contents(strict=False)
                self._collect_manifest_ids_and_bookpaths()
                preview_existing_ids = set(self._existing_ids)
                preview_existing_bps = set(self._existing_bookpaths)
                preview_deleted_bps = set(self._session_deleted_bookpaths)
                preview_has_addbp = hasattr(self.bk, 'addbookpath')
                if hasattr(self.bk, 'id_to_mime'):
                    for im in sel_snap:
                        try:
                            im['mime'] = self.bk.id_to_mime(im['id'])
                        except Exception:
                            pass
                state['cover_info'] = cover_info
            except Exception as scan_err:
                lbl_summary.config(text=f"扫描电子书内容失败: {scan_err}")
                messagebox.showerror("重命名预览失败", f"扫描电子书内容失败:\n{scan_err}", parent=win)
                _close_plan()
                return

            lbl_summary.config(text="正在后台分析全书调用顺序，请稍候...")
            threading.Thread(
                target=_worker_rename_preview,
                args=(
                    sel_snap, cover_info, html_contents, css_contents, prefix, opts,
                    preview_existing_ids, preview_existing_bps, preview_deleted_bps,
                    preview_has_addbp, plan_q,
                ),
                daemon=True
            ).start()
            state['poll'] = win.after(30, _poll)

        win.update_idletasks()
        cx = max(0, self.root.winfo_x() + (self.root.winfo_width() - win_w) // 2)
        cy = max(0, self.root.winfo_y() + (self.root.winfo_height() - win_h) // 2)
        win.geometry(f"+{cx}+{cy}")
        state['scan_job'] = win.after(10, _begin_scan)

    def _get_cover_hrefs_and_ids(self, strict=False):
        """识别 EPUB 2 (meta cover) 与 EPUB 3 (properties='cover-image') 封面资源"""
        cover_hrefs = set()
        cover_ids = set()
        cover_html_hrefs = set()
        cover_html_ids = set()

        if self.bk is None:
            return cover_hrefs, cover_ids, cover_html_hrefs, cover_html_ids

        try:
            meta_xml = self.bk.getmetadataxml()
            if meta_xml:
                for m_tag in _RE_META_TAG.finditer(_RE_HTML_COMMENT.sub('', meta_xml)):
                    attrs = {k.lower(): v for k, v, _, _, _ in iter_tag_attributes(m_tag.group(0))}
                    if attrs.get('name', '').strip().lower() == 'cover':
                        cid = attrs.get('content', '').strip()
                        if cid:
                            cover_ids.add(cid)
                            try:
                                href = self.bk.id_to_href(cid)
                                if href:
                                    cover_hrefs.add(normalize_manifest_href(href))
                            except Exception:
                                pass
        except Exception as meta_err:
            if strict:
                raise RuntimeError(f"读取 OPF 元数据以识别封面失败: {meta_err}") from meta_err

        try:
            # 规范修复：使用 manifest_epub3_iter() 获取第 4 列 properties，而非 3 元组的 manifest_iter()
            if hasattr(self.bk, 'manifest_epub3_iter'):
                manifest_items = self.bk.manifest_epub3_iter()
            else:
                manifest_items = self.bk.manifest_iter()

            for item in manifest_items:
                item_id = item[0]
                item_href = normalize_manifest_href(item[1])
                props = str(item[3]) if len(item) >= 4 and item[3] else ""

                prop_tokens = set(props.split())
                if 'cover-image' in prop_tokens:
                    cover_ids.add(item_id)
                    cover_hrefs.add(item_href)
                if 'cover' in prop_tokens and item_href.lower().endswith(('.html', '.xhtml')):
                    cover_html_ids.add(item_id)
                    cover_html_hrefs.add(item_href)
                if item_id.lower() in ('cover', 'cover-image', 'cover_image'):
                    if posixpath.splitext(item_href.lower())[1] in IMAGE_EXTENSIONS:
                        cover_ids.add(item_id)
                        cover_hrefs.add(item_href)
        except Exception as man_err:
            if strict:
                raise RuntimeError(f"遍历 Manifest 以识别封面失败: {man_err}") from man_err

        # 补充扫描 EPUB 2 OPF <guide> 中的 type="cover" 封面页（兼容 Sigil 4 元组 (type, title, href, id) 及 3 元组）
        if hasattr(self.bk, 'guide_iter'):
            try:
                for entry in self.bk.guide_iter():
                    if not entry or len(entry) < 3:
                        continue
                    gtype = entry[0]
                    ghref = entry[2]
                    gid = entry[3] if len(entry) >= 4 else None
                    if (gtype or '').strip().lower() == 'cover' and ghref:
                        clean_ghref, _ = split_url_suffix(ghref)
                        norm_ghref = normalize_manifest_href(clean_ghref)
                        if norm_ghref:
                            if not gid and hasattr(self.bk, 'href_to_id'):
                                try:
                                    gid = self.bk.href_to_id(clean_ghref) or self.bk.href_to_id(norm_ghref)
                                except Exception:
                                    gid = None
                            if posixpath.splitext(norm_ghref.lower())[1] in IMAGE_EXTENSIONS:
                                cover_hrefs.add(norm_ghref)
                                if gid:
                                    cover_ids.add(gid)
                            else:
                                cover_html_hrefs.add(norm_ghref)
                                if gid:
                                    cover_html_ids.add(gid)
            except Exception as guide_err:
                if strict:
                    raise RuntimeError(f"遍历 OPF Guide 以识别封面页失败: {guide_err}") from guide_err

        return cover_hrefs, cover_ids, cover_html_hrefs, cover_html_ids

    def _get_html_and_svg_contents(self, strict=False):
        """
        按 Spine 顺序读取 XHTML（text_iter 已内置 Spine 排序）与独立 SVG 内容并缓存。
        当 strict=True（批量重命名与引用更新）时采用 fail-closed 策略：
        任一遍历或文件读取失败都会明确报告文件及错误原因并抛出异常，绝不返回部分扫描结果。
        """
        if self.bk is None:
            return []

        text_files = []
        seen_ids = set()

        # 规范修复：text_iter() 直接按 Spine 顺序返回 (id, href)，避免误用 spine_iter() 的 (id, linear, href)
        if hasattr(self.bk, 'text_iter'):
            try:
                for html_id, raw_href in self.bk.text_iter():
                    text_files.append((html_id, normalize_manifest_href(raw_href)))
                    seen_ids.add(html_id)
            except Exception as e:
                if strict:
                    raise RuntimeError(f"遍历电子书 Spine 文本列表 (text_iter) 失败: {e}") from e

        if hasattr(self.bk, 'manifest_iter'):
            try:
                for item_id, raw_href, item_mime in self.bk.manifest_iter():
                    if item_id in seen_ids:
                        continue
                    lower_href = raw_href.lower()
                    if (
                        item_mime in ('image/svg+xml', 'application/xhtml+xml', 'text/html')
                        or lower_href.endswith(('.svg', '.xhtml', '.html', '.htm'))
                    ):
                        text_files.append((item_id, normalize_manifest_href(raw_href)))
                        seen_ids.add(item_id)
            except Exception as e:
                if strict:
                    raise RuntimeError(f"遍历电子书 Manifest 收集 XHTML/SVG 列表失败: {e}") from e

        contents = []
        read_failures = []
        for file_id, file_href in text_files:
            try:
                data = self.bk.readfile(file_id)
                if data is None:
                    msg = f"文件 '{file_href}' (ID: {file_id}): 读取返回空数据 (None)"
                    if strict:
                        read_failures.append(msg)
                    continue
                text, is_bytes = safe_decode_text(data, strict=strict)
                contents.append((file_id, file_href, text, is_bytes))
            except Exception as e:
                msg = f"文件 '{file_href}' (ID: {file_id}): {e}"
                if strict:
                    read_failures.append(msg)
                else:
                    print(f"读取文本/SVG文件 {file_href} 内容失败: {e}")

        if strict and read_failures:
            detail = "\n".join(f"  - {line}" for line in read_failures)
            raise RuntimeError(
                f"全书 XHTML/SVG 引用收集不完整，以下 {len(read_failures)} 个文件读取失败，已中止重命名/格式转换：\n{detail}"
            )
        return contents

    def _get_css_contents(self, strict=False):
        """
        Fail-closed 收集全书外部 CSS 内容并严格解码，供重命名/格式转换提交阶段复用。
        - 空文件 (b'' / '') 视为合法空 CSS；
        - 遍历异常、readfile 返回 None、读取或严格解码失败在 strict=True 时一律抛出 RuntimeError，阻止提交。
        """
        if self.bk is None:
            return []

        css_files = []
        seen_ids = set()

        if hasattr(self.bk, 'css_iter'):
            try:
                for css_id, raw_css_href in self.bk.css_iter():
                    css_files.append((css_id, normalize_manifest_href(raw_css_href)))
                    seen_ids.add(css_id)
            except Exception as e:
                if strict:
                    raise RuntimeError(f"遍历电子书 CSS 列表 (css_iter) 失败: {e}") from e

        if hasattr(self.bk, 'manifest_iter'):
            try:
                for item_id, raw_href, item_mime in self.bk.manifest_iter():
                    if item_id in seen_ids:
                        continue
                    if (
                        (item_mime or '').strip().lower() == 'text/css'
                        or raw_href.lower().endswith('.css')
                    ):
                        css_files.append((item_id, normalize_manifest_href(raw_href)))
                        seen_ids.add(item_id)
            except Exception as e:
                if strict:
                    raise RuntimeError(f"遍历电子书 Manifest 收集 CSS 列表失败: {e}") from e

        contents = []
        read_failures = []
        for css_id, css_href in css_files:
            try:
                data = self.bk.readfile(css_id)
                if data is None:
                    msg = f"CSS 文件 '{css_href}' (ID: {css_id}): 读取返回空数据 (None)"
                    if strict:
                        read_failures.append(msg)
                    continue
                # 允许合法空 CSS 文件 (b'' 或 '')，并执行严格编码解码
                text, is_bytes = safe_decode_text(data, strict=strict)
                contents.append((css_id, css_href, text, is_bytes))
            except Exception as e:
                msg = f"CSS 文件 '{css_href}' (ID: {css_id}): {e}"
                if strict:
                    read_failures.append(msg)
                else:
                    print(f"读取 CSS 文件 {css_href} 内容失败: {e}")

        if strict and read_failures:
            detail = "\n".join(f"  - {line}" for line in read_failures)
            raise RuntimeError(
                f"全书外部 CSS 引用收集不完整，以下 {len(read_failures)} 个文件读取/解码失败，已中止重命名/格式转换：\n{detail}"
            )
        return contents

    def _collect_manifest_ids_and_bookpaths(self):
        """
        fail-closed 收集全书已有 Manifest ID 与 Bookpath（合入本会话已删除集合防跨批次冲突）。
        若 Manifest 遍历或 Bookpath 解析失败，立即抛出 RuntimeError，禁止继续生成新条目。
        """
        self._manifest_inventory_complete = False
        existing_ids = set(self._session_deleted_ids)
        existing_bookpaths = set(self._session_deleted_bookpaths)
        has_bookpath = hasattr(self.bk, 'id_to_bookpath')

        try:
            manifest_entries = list(self.bk.manifest_iter())
        except Exception as e:
            raise RuntimeError(f"收集全书 Manifest ID 与 Bookpath 失败 (manifest_iter 异常): {e}") from e

        for item_id, raw_href, _ in manifest_entries:
            if not item_id:
                raise RuntimeError(f"Manifest 存在无效空 ID 条目 (href='{raw_href}')，禁止继续生成新条目")
            existing_ids.add(item_id)
            if has_bookpath:
                try:
                    bp = self.bk.id_to_bookpath(item_id)
                except Exception as bp_err:
                    raise RuntimeError(
                        f"获取 Manifest 条目 '{item_id}' ({raw_href}) 的 Bookpath 失败: {bp_err}"
                    ) from bp_err
                if not bp:
                    raise RuntimeError(
                        f"Manifest 条目 '{item_id}' ({raw_href}) 返回空 Bookpath，禁止继续生成新条目"
                    )
                existing_bookpaths.add(normalize_bookpath(bp).lower())
            else:
                bp = raw_href
                if not bp:
                    raise RuntimeError(
                        f"Manifest 条目 '{item_id}' 缺少有效 href 路径，禁止继续生成新条目"
                    )
                existing_bookpaths.add(normalize_manifest_href(bp).lower())

        self._existing_ids = existing_ids
        self._existing_bookpaths = existing_bookpaths
        self._manifest_inventory_complete = True

    def _compute_rename_stems(self, selected_imgs, cover_info, html_contents, cancel_event=None):
        return _compute_rename_stems_pure(self.images, selected_imgs, cover_info, html_contents, cancel_event=cancel_event)

    @staticmethod
    def _estimate_image_mem_bytes(img_info):
        """根据图片头分辨率估算在途解码内存占用（按 RGBA 4 字节/像素，无尺寸信息时按压缩体积 4 倍兜底）"""
        w = img_info.get('width', 0) or 0
        h = img_info.get('height', 0) or 0
        if w > 0 and h > 0:
            return w * h * 4
        return max((img_info.get('size', 0) or 0) * 4, 4 * 1024 * 1024)

    def _fill_executor(self, opts, run_id, result_q):
        if self.bk is None or self._is_cancelled or self.executor is None or run_id != self._run_id:
            return False
        if getattr(self, '_run_cancel_event', None) is not None and self._run_cancel_event.is_set():
            return False
        if getattr(self, '_prep_status', 'done') != 'done':
            return False

        target_active = self.threads + 2
        fill_deadline = time.monotonic() + FILL_EXECUTOR_TIME_BUDGET_S
        dispatched = 0
        hit_budget = False
        while len(self.active_futures) < target_active and self.process_queue and not self._is_cancelled:
            if dispatched > 0 and time.monotonic() >= fill_deadline:
                hit_budget = True
                break
            next_img = self.process_queue[0]
            est_mem = self._estimate_image_mem_bytes(next_img)
            # 按内存预算控制并发峰值：允许至少 1 个超大任务独占执行，避免死锁
            if self.active_futures and (self.inflight_mem_bytes + est_mem > MAX_INFLIGHT_MEM_BYTES):
                break

            img_info = self.process_queue.popleft()
            dispatched += 1
            try:
                raw_data = self.bk.readfile(img_info['id'])
                if raw_data is None:
                    raise ValueError("读取得到空字节数据")
                temp_dir_path = getattr(self, '_run_temp_dir_path', None)
                future = self.executor.submit(
                    _worker_process_single_image,
                    dict(img_info), opts, raw_data, result_q, self._run_cancel_event, temp_dir_path
                )
                self.active_futures[future] = (img_info['id'], est_mem)
                self.inflight_mem_bytes += est_mem
            except Exception as e:
                err_msg = f"读取图片 {img_info['filename']} 失败: {e}"
                print(err_msg)
                result_q.put((False, img_info['id'], err_msg, None, 0, 'error'))
        return hit_budget

    def _ensure_temp_dir(self):
        if self.temp_dir is None:
            try:
                self.temp_dir = tempfile.TemporaryDirectory(prefix="sigil_compress_")
            except Exception as e:
                print(f"创建临时缓存目录失败: {e}")
        return self.temp_dir

    def _write_temp_bytes(self, data, prefix="tmp_"):
        """原子化写入唯一临时文件：成功返回路径，失败则清理残缺文件并返回 None"""
        tdir = self._ensure_temp_dir()
        if tdir is None:
            return None
        return _write_temp_bytes_in_dir(tdir.name, data, prefix=prefix)

    def _cleanup_temp_dir(self):
        if self.temp_dir is not None:
            try:
                self.temp_dir.cleanup()
            except Exception as e:
                print(f"清理临时目录失败: {e}")
            self.temp_dir = None

    def _read_staged_bytes(self, item):
        temp_path = item.get('temp_path')
        if temp_path and os.path.exists(temp_path):
            with open(temp_path, 'rb') as f:
                return f.read()
        return item.get('data')

    def _on_run_button_click(self):
        """主操作按钮统一分发：空闲时启动处理，批处理进行中点击则安全中断当前任务"""
        if self._is_processing:
            self.stop_current_batch()
        else:
            self.run_process()

    def stop_current_batch(self):
        """仅中止当前尚未提交的批处理任务，不丢弃本会话此前已成功提交的批次，并恢复界面就绪"""
        if not self._is_processing or self._is_cancelled or getattr(self, '_is_stopping', False):
            return
        self._is_stopping = True
        self._batch_stopped = True
        if getattr(self, '_run_cancel_event', None) is not None:
            self._run_cancel_event.set()
        self._run_id += 1
        if self._check_queue_job and self.root:
            try:
                self.root.after_cancel(self._check_queue_job)
            except Exception:
                pass
            self._check_queue_job = None
        if hasattr(self, 'process_queue') and self.process_queue is not None:
            self.process_queue.clear()
        if hasattr(self, 'active_futures') and isinstance(self.active_futures, dict):
            self.active_futures.clear()
        self.inflight_mem_bytes = 0
        self.staged_inplace = []
        self.staged_renames = []
        self.staged_add_delete = []
        self.staged_id_map = {}
        self.staged_href_map = {}
        self.staged_bookpath_map = {}
        self._cached_html_contents = None
        self._cached_css_contents = None

        if hasattr(self, 'btn_run'):
            try:
                self.btn_run.config(style="Processing.TButton", state=tk.DISABLED, text="⏳ 正在安全中断...")
            except Exception:
                pass

        # 异步等待旧工作池线程彻底退出后再清理临时目录并恢复界面，避免新旧线程池叠加占用内存或临时目录竞态
        self._shutdown_executor_async(on_done=self._finish_stopped_batch)

    def _finish_stopped_batch(self):
        self._cleanup_temp_dir()
        self._run_temp_dir_path = None
        self._is_stopping = False
        self._is_processing = False
        if hasattr(self, 'btn_run'):
            self.btn_run.config(style="Accent.TButton", text="🚀 执 行 处 理")
        self._set_ui_enabled(True)
        self.update_states()
        if hasattr(self, 'lbl_status'):
            self._update_status_bar()
            cur = self.lbl_status.cget("text")
            self.lbl_status.config(text=f"{cur}   |   已中断当前任务（本批未写入，此前已提交修改保留）")

    def run_process(self):
        if self._ui_disabled or self.bk is None:
            return
        if self.fatal_error:
            messagebox.showerror(
                "需要重启插件",
                "此前提交阶段发生严重错误，当前缓冲区状态已锁定。请先关闭插件窗口让 Sigil 自动丢弃异常变更，再重新打开插件。",
                parent=self.root
            )
            return

        self._is_cancelled = False
        self._batch_stopped = False
        self._close_auxiliary_windows()

        opts = self._collect_current_opts()
        self.save_prefs()

        selected_imgs = [img for img in self.images if img['selected']]
        if not selected_imgs or not self._has_active_features():
            return

        self._is_processing = True
        self._is_stopping = False
        self._set_ui_enabled(False)
        self._cleanup_temp_dir()
        tdir = self._ensure_temp_dir()
        self._run_temp_dir_path = tdir.name if tdir is not None else None
        self._cached_html_contents = None
        self._cached_css_contents = None

        try:
            self.btn_run.config(style="Processing.TButton", state=tk.DISABLED, text="⚙ 正在准备处理...")
            if self.root is not None:
                self.root.update_idletasks()

            self.success_count = 0
            self.skipped_count = 0
            self.kept_orig_count = 0
            self.error_count = 0
            self.processed_count = 0
            self.total_orig_bytes = 0
            self.total_new_bytes = 0
            self.error_details.clear()

            self.staged_inplace = []
            self.staged_renames = []
            self.staged_add_delete = []
            self.staged_id_map = {}
            self.staged_href_map = {}
            self.staged_bookpath_map = {}
            self._rename_stems = {}
            self._current_opts = dict(opts)
            self._rename_scan_complete = False
            self.lossy_meta_fallback_files = []
            self.cmyk_icc_fallback_files = []
            self.webp_exact_fallback_files = []
            self.jpeg_exif_too_long_files = []

            # Fail-closed 收集全书已有 Manifest ID 与 Bookpath（任一失败直接中止，禁止继续生成新条目）
            self._collect_manifest_ids_and_bookpaths()

            self._run_id += 1
            current_run_id = self._run_id
            cancel_event = threading.Event()
            self._run_cancel_event = cancel_event

            self.threads = max(1, min(os.cpu_count() or 4, MAX_WORKERS))
            # 每次新任务创建独立守护工作池，避免退出时阻塞等待或跨线程释放 Tk 对象
            self.executor = _DaemonWorkerPool(max_workers=self.threads)

            result_q = queue.Queue()
            prep_q = queue.Queue()
            self.process_queue = deque(selected_imgs)
            self.active_futures = {}
            self.inflight_mem_bytes = 0

            if opts.get('batch_rename'):
                cover_info = self._get_cover_hrefs_and_ids(strict=True)
                self._cached_html_contents = self._get_html_and_svg_contents(strict=True)
                self._cached_css_contents = self._get_css_contents(strict=True)
                self._prep_status = 'pending'
                selected_snap = [dict(im) for im in selected_imgs]
                self.executor.submit(
                    _worker_async_prepare, None, selected_snap, cover_info,
                    self._cached_html_contents, prep_q, cancel_event, opts.get('rename_prefix', 'p')
                )
            else:
                # 格式转换同样可能导致扩展名变更与全书引用改写，提前执行 Fail-Closed HTML/SVG 与 CSS 预检并缓存
                if opts.get('do_conv'):
                    self._cached_html_contents = self._get_html_and_svg_contents(strict=True)
                    self._cached_css_contents = self._get_css_contents(strict=True)
                self._prep_status = 'done'
                self._fill_executor(opts, current_run_id, result_q)

            if not self._is_cancelled:
                init_btn_text = (
                    "⏹ 计算重命名中…（点击中断当前任务）"
                    if self._prep_status == 'pending'
                    else "⏹ 处理进度 0%（点击中断当前任务）"
                )
                self.btn_run.config(style="Processing.TButton", text=init_btn_text)
                self.btn_run.state(['!disabled'])
                self._check_queue_job = self.root.after(
                    50, lambda: self.check_queue(len(selected_imgs), opts, current_run_id, result_q, prep_q)
                )

        except Exception as setup_err:
            if getattr(self, '_run_cancel_event', None) is not None:
                self._run_cancel_event.set()
            self._run_id += 1
            err_msg = f"初始化处理任务失败: {setup_err}\n{traceback.format_exc()}"
            print(err_msg)
            self.error_details.append(err_msg)
            self._shutdown_executor_async(on_done=self._finish_failed_run)

    def _shutdown_executor_async(self, on_done=None):
        """在非 GUI 线程中等待旧执行器完全退出并清理，防止 wait=True 阻塞 Tk 主线程"""
        old_executor = self.executor
        self.executor = None
        if old_executor is None:
            if on_done is not None:
                on_done()
            return

        cleanup_q = queue.Queue()

        def _cleanup_worker():
            try:
                try:
                    old_executor.shutdown(wait=True, cancel_futures=True)
                except TypeError:
                    old_executor.shutdown(wait=True)
            except Exception:
                pass
            finally:
                cleanup_q.put(True)

        threading.Thread(target=_cleanup_worker, daemon=True).start()

        def _poll_cleanup():
            self._check_queue_job = None
            try:
                cleanup_q.get_nowait()
            except queue.Empty:
                if self.root is not None and not self._is_cancelled:
                    self._check_queue_job = self.root.after(40, _poll_cleanup)
                return
            if on_done is not None and not self._is_cancelled:
                on_done()

        if self.root is not None and not self._is_cancelled:
            self._check_queue_job = self.root.after(40, _poll_cleanup)
        elif on_done is not None and not self._is_cancelled:
            on_done()

    def _finish_failed_run(self):
        if hasattr(self, 'active_futures') and isinstance(self.active_futures, dict):
            self.active_futures.clear()
        self.inflight_mem_bytes = 0
        self._is_processing = False
        if hasattr(self, 'btn_run'):
            self.btn_run.config(style="Error.TButton", state=tk.DISABLED, text="❌ 准备失败")
        self._show_error_summary()
        self._cleanup_temp_dir()
        if self._is_cancelled or self.root is None or not self.root.winfo_exists():
            return
        if hasattr(self, 'btn_run') and not self.fatal_error:
            self.btn_run.config(style="Accent.TButton", text="🚀 执 行 处 理")
        self._set_ui_enabled(True)

    def check_queue(self, total, opts, run_id, result_q, prep_q):
        self._check_queue_job = None

        if self._is_cancelled or run_id != self._run_id:
            return

        if self._modal_pause:
            self._check_queue_job = self.root.after(
                100, lambda: self.check_queue(total, opts, run_id, result_q, prep_q)
            )
            return

        if self.bk is None:
            self._is_processing = False
            self._set_ui_enabled(True)
            return

        if self._prep_status == 'pending':
            try:
                prep_ok, prep_payload = prep_q.get_nowait()
                if prep_ok:
                    self._rename_stems = prep_payload or {}
                    self._rename_scan_complete = True
                    self._prep_status = 'done'
                    self._fill_executor(opts, run_id, result_q)
                else:
                    self._prep_status = 'failed'
                    if prep_payload:
                        self.error_details.append(prep_payload)
            except queue.Empty:
                if not self._is_cancelled and run_id == self._run_id:
                    prep_txt = "⏹ 计算重命名中…（点击中断当前任务）"
                    if 'disabled' in self.btn_run.state():
                        self.btn_run.state(['!disabled'])
                    if self.btn_run.cget('text') != prep_txt:
                        self.btn_run.config(text=prep_txt)
                    self._check_queue_job = self.root.after(
                        50, lambda: self.check_queue(total, opts, run_id, result_q, prep_q)
                    )
                return

        if self._prep_status == 'failed':
            # 设置协作式取消信号，阻止后续派发，并在后台线程异步等待旧执行器退出，不阻塞 GUI 主线程
            if getattr(self, '_run_cancel_event', None) is not None:
                self._run_cancel_event.set()
            self._run_id += 1
            self.btn_run.config(style="Error.TButton", state=tk.DISABLED, text="⏳ 正在清理任务...")
            self._shutdown_executor_async(on_done=self._finish_failed_run)
            return

        has_bookpath = hasattr(self.bk, 'id_to_bookpath')
        has_id_props = hasattr(self.bk, 'id_to_properties')
        rename_stems = self._rename_stems

        consumed_in_tick = 0
        hit_tick_limit = False
        tick_deadline = time.monotonic() + CHECK_QUEUE_TIME_BUDGET_S
        try:
            while not self._is_cancelled and run_id == self._run_id:
                if consumed_in_tick >= MAX_RESULTS_PER_TICK or (consumed_in_tick > 0 and time.monotonic() >= tick_deadline):
                    hit_tick_limit = True
                    break
                item_res = result_q.get_nowait()
                consumed_in_tick += 1
                worker_temp_path = None
                if len(item_res) >= 9:
                    success, img_id, result, target_fmt, orig_len, status, img_warnings, worker_temp_path, new_len = item_res[:9]
                elif len(item_res) >= 7:
                    success, img_id, result, target_fmt, orig_len, status, img_warnings = item_res[:7]
                    new_len = len(result) if result is not None else orig_len
                else:
                    success, img_id, result, target_fmt, orig_len, status = item_res
                    img_warnings = []
                    new_len = len(result) if result is not None else orig_len
                self.processed_count += 1

                if not success:
                    self.error_count += 1
                    err_msg = f"处理图片 {img_id} 失败: {result}"
                    print(err_msg)
                    self.error_details.append(err_msg)
                    continue

                has_encoded_payload = (result is not None or worker_temp_path is not None)

                try:
                    old_href = normalize_manifest_href(self.bk.id_to_href(img_id))
                    old_bookpath = normalize_bookpath(self.bk.id_to_bookpath(img_id)) if has_bookpath else old_href

                    old_basename = posixpath.basename(old_bookpath)
                    old_bookpath_dir = posixpath.dirname(old_bookpath)
                    old_href_dir = posixpath.dirname(old_href)

                    old_mime = None
                    if hasattr(self.bk, 'id_to_mime'):
                        try:
                            old_mime = self.bk.id_to_mime(img_id)
                        except Exception:
                            pass
                    if not old_mime:
                        old_mime = get_image_mime(old_basename)
                    old_mime_norm = normalize_image_mime(old_mime)

                    old_raw_ext = old_basename.rsplit('.', 1)[-1] if '.' in old_basename else ''
                    old_ext = old_raw_ext.upper() if old_raw_ext else ''
                    if old_ext == 'JPG':
                        old_ext = 'JPEG'

                    target_fmt_norm = (target_fmt or old_ext or 'PNG').upper()
                    if target_fmt_norm == 'JPG':
                        target_fmt_norm = 'JPEG'
                    target_mime_norm = normalize_image_mime(_FORMAT_TO_MIME.get(target_fmt_norm, ''))

                    mime_changed = bool(
                        has_encoded_payload
                        and target_mime_norm
                        and old_mime_norm
                        and target_mime_norm != old_mime_norm
                    )
                    fmt_changed = bool(opts.get('do_conv')) and has_encoded_payload and (
                        mime_changed or (bool(old_ext) and target_fmt_norm != old_ext) or (not old_ext)
                    )
                    ext_mismatch_fix = bool(
                        mime_changed
                        and target_fmt_norm
                        and ((bool(old_ext) and target_fmt_norm != old_ext) or (not old_ext))
                    )
                    is_batch_renamed = bool(opts.get('batch_rename')) and (img_id in rename_stems)

                    if fmt_changed or ext_mismatch_fix:
                        new_ext = 'jpg' if target_fmt_norm == 'JPEG' else target_fmt_norm.lower()
                    else:
                        new_ext = old_raw_ext

                    name_part = rename_stems[img_id] if is_batch_renamed else (old_basename.rsplit('.', 1)[0] if '.' in old_basename else old_basename)

                    candidate_basename = f"{name_part}.{new_ext}" if new_ext else name_part
                    candidate_bookpath = normalize_bookpath(posixpath.join(old_bookpath_dir, candidate_basename)) if old_bookpath_dir else candidate_basename
                    candidate_href = normalize_bookpath(posixpath.join(old_href_dir, candidate_basename)) if old_href_dir else candidate_basename

                    if candidate_bookpath != old_bookpath or mime_changed:
                        if status == 'encoded_lossy_meta_fallback':
                            self.lossy_meta_fallback_files.append(old_basename)
                        if 'cmyk_icc_fallback' in img_warnings:
                            self.cmyk_icc_fallback_files.append(old_basename)
                        if 'webp_exact_fallback' in img_warnings:
                            self.webp_exact_fallback_files.append(old_basename)
                        if 'jpeg_exif_too_long' in img_warnings:
                            self.jpeg_exif_too_long_files.append(old_basename)
                        # 需要变更文件名/扩展名或 Manifest MIME：先暂存，全部完成后统一预释放旧路径再消解冲突
                        temp_path = worker_temp_path
                        if temp_path is None and result is not None:
                            temp_path = self._write_temp_bytes(result, prefix="tmp_")
                            if temp_path is not None:
                                result = None

                        old_props = self.bk.id_to_properties(img_id) if has_id_props else None
                        old_fallback = self.bk.id_to_fallback(img_id) if hasattr(self.bk, 'id_to_fallback') else None
                        old_overlay = self.bk.id_to_overlay(img_id) if hasattr(self.bk, 'id_to_overlay') else None

                        self.staged_renames.append({
                            'id': img_id,
                            'old_href': old_href,
                            'old_bookpath': old_bookpath,
                            'old_href_dir': old_href_dir,
                            'old_bookpath_dir': old_bookpath_dir,
                            'old_mime': old_mime,
                            'fmt_changed': fmt_changed,
                            'mime_changed': mime_changed,
                            'actual_fmt': target_fmt_norm if (result is not None or temp_path is not None) else None,
                            'name_part': name_part,
                            'new_ext': new_ext,
                            'candidate_basename': candidate_basename,
                            'candidate_bookpath': candidate_bookpath,
                            'candidate_href': candidate_href,
                            'properties': old_props,
                            'fallback': old_fallback,
                            'overlay': old_overlay,
                            'temp_path': temp_path,
                            'data': result,
                        })
                    elif has_encoded_payload:
                        # 原地覆盖同样暂存至临时文件，待全批次无错后统一提交，避免部分失败产生半提交
                        if status == 'encoded_lossy_meta_fallback':
                            self.lossy_meta_fallback_files.append(old_basename)
                        if 'cmyk_icc_fallback' in img_warnings:
                            self.cmyk_icc_fallback_files.append(old_basename)
                        if 'webp_exact_fallback' in img_warnings:
                            self.webp_exact_fallback_files.append(old_basename)
                        if 'jpeg_exif_too_long' in img_warnings:
                            self.jpeg_exif_too_long_files.append(old_basename)
                        temp_path = worker_temp_path
                        if temp_path is None and result is not None:
                            temp_path = self._write_temp_bytes(result, prefix="inp_")
                            if temp_path is not None:
                                result = None
                        self.staged_inplace.append({
                            'id': img_id,
                            'temp_path': temp_path,
                            'data': result,
                        })
                    else:
                        if status == 'kept_original':
                            self.kept_orig_count += 1
                        else:
                            self.skipped_count += 1

                    self.total_orig_bytes += orig_len
                    self.total_new_bytes += new_len

                except Exception as stage_err:
                    err_msg = f"写入/暂存图片 {img_id} 失败: {stage_err}\n{traceback.format_exc()}"
                    print(err_msg)
                    self.error_details.append(err_msg)
                    self.error_count += 1

        except queue.Empty:
            pass

        if self._is_cancelled:
            return

        done_futures = [f for f in self.active_futures if f.done()]
        for f in done_futures:
            img_id, est_mem = self.active_futures.pop(f)
            self.inflight_mem_bytes = max(0, self.inflight_mem_bytes - est_mem)
            try:
                exc = f.exception()
                if exc is not None:
                    err_msg = f"Worker 线程处理图片 ({img_id}) 发生未捕获异常: {exc}"
                    print(err_msg)
                    result_q.put((False, img_id, err_msg, None, 0, 'error'))
            except Exception:
                pass

        progress_percent = int((self.processed_count / total) * 100) if total > 0 else 0
        prog_txt = f"⏹ 处理进度 {progress_percent}%（点击中断当前任务）"
        if 'disabled' in self.btn_run.state():
            self.btn_run.state(['!disabled'])
        if self.btn_run.cget('text') != prog_txt:
            self.btn_run.config(text=prog_txt)

        fill_hit_budget = self._fill_executor(opts, run_id, result_q)

        if self.processed_count >= total:
            self.btn_run.config(state=tk.DISABLED, text="⏳ 正在提交变更...")
            if self.root is not None:
                self.root.update_idletasks()
            if self.executor:
                try:
                    self.executor.shutdown(wait=False, cancel_futures=True)
                except TypeError:
                    self.executor.shutdown(wait=False)
                self.executor = None

            committed_inplace_ids = []
            committed_renamed_id_map = {}
            if (self.staged_inplace or self.staged_renames) and self.error_count == 0:
                try:
                    committed_inplace_ids = [it['id'] for it in self.staged_inplace]
                    self._commit_all_staged_changes()
                    committed_renamed_id_map = dict(self.staged_id_map)
                except Exception as commit_exc:
                    wrote_bk = getattr(self, '_commit_wrote_bk', False)
                    if wrote_bk:
                        self.fatal_error = True
                        err_msg = (
                            f"提交变更时发生错误: {commit_exc}\n"
                            f"关闭本插件窗口后，Sigil 将自动丢弃本次所有变更以保护原电子书。"
                        )
                    else:
                        err_msg = (
                            f"提交前安全预检未通过（本批次未写入任何文件，原电子书与此前已提交修改未受影响）:\n"
                            f"{commit_exc}"
                        )
                    print(err_msg)
                    self.error_count += 1
                    self.error_details.append(err_msg)
            elif (self.staged_inplace or self.staged_renames) and self.error_count > 0:
                self.error_details.append("由于部分图片处理失败，已自动跳过本批次全部写入与文件名变更，原电子书未被修改。")

            self._cleanup_temp_dir()
            self._run_temp_dir_path = None
            self._cached_html_contents = None
            self._cached_css_contents = None
            self._is_processing = False

            if not self._is_cancelled:
                self.btn_run.config(style="Accent.TButton", text="🚀 执 行 处 理")

                if self.error_details:
                    self._show_error_summary()
                else:
                    diff_bytes = self.total_orig_bytes - self.total_new_bytes
                    pct = (diff_bytes / float(self.total_orig_bytes) * 100.0) if self.total_orig_bytes > 0 else 0.0
                    if diff_bytes >= 0:
                        delta_str = f"共节省 {format_bytes(diff_bytes)} (-{pct:.1f}%)"
                    else:
                        delta_str = f"增加 {format_bytes(-diff_bytes)} (+{-pct:.1f}%)"

                    skip_detail = f"（含防膨胀保留 {self.kept_orig_count} 张）" if self.kept_orig_count else ""
                    def _fmt_sample_names(names):
                        s = "、".join(names[:5])
                        if len(names) > 5:
                            s += f" 等 {len(names)} 张"
                        return s

                    extra_notices = []
                    if getattr(self, 'lossy_meta_fallback_files', None):
                        extra_notices.append(
                            f"\n• 有损重编码提示：有 {len(self.lossy_meta_fallback_files)} 张 JPEG 因存在 EXIF 方向旋转/CMYK/结构限制无法无损剥离元数据，"
                            f"已采用有损重编码完成清理（{_fmt_sample_names(self.lossy_meta_fallback_files)}）"
                        )
                    if getattr(self, 'cmyk_icc_fallback_files', None):
                        extra_notices.append(
                            f"\n• CMYK ICC 回退提示：有 {len(self.cmyk_icc_fallback_files)} 张 CMYK 图片携带的 ICC 配置文件无效或不可用，"
                            f"已回退为普通 RGB 转换（{_fmt_sample_names(self.cmyk_icc_fallback_files)}）"
                        )
                    if getattr(self, 'webp_exact_fallback_files', None):
                        extra_notices.append(
                            f"\n• WebP exact 回退提示：当前 Pillow 版本低于 9.4.0，不支持无损 WebP exact 参数，"
                            f"有 {len(self.webp_exact_fallback_files)} 张图片已回退为标准无损 WebP 编码（{_fmt_sample_names(self.webp_exact_fallback_files)}）"
                        )
                    if getattr(self, 'jpeg_exif_too_long_files', None):
                        extra_notices.append(
                            f"\n• JPEG EXIF 裁剪提示：有 {len(self.jpeg_exif_too_long_files)} 张图片的 EXIF 超过 JPEG APP1 64KB 上限，"
                            f"已自动剔除超大私有块或省略 EXIF 以保证正常保存（{_fmt_sample_names(self.jpeg_exif_too_long_files)}）"
                        )
                    extra_notice_str = "".join(extra_notices)
                    summary_msg = (
                        f"图片处理完成并已刷入 Sigil 缓冲区！\n\n"
                        f"• 处理写入：{self.success_count} 张  |  跳过：{self.skipped_count + self.kept_orig_count} 张{skip_detail}\n"
                        f"• 体积变化：{format_bytes(self.total_orig_bytes)} → {format_bytes(self.total_new_bytes)}（{delta_str}）{extra_notice_str}\n\n"
                        f"提示：关闭本插件窗口后，Sigil 主界面将自动刷新并呈现最新更改。"
                    )
                    messagebox.showinfo("处理完成", summary_msg, parent=self.root)

                if self._is_cancelled or self.root is None or not self.root.winfo_exists():
                    return
                if self.fatal_error:
                    self.btn_run.config(style="Error.TButton", state=tk.DISABLED, text="❌ 提交异常，请关闭窗口")
                else:
                    if self.success_count > 0:
                        self._refresh_images_incremental(committed_inplace_ids, committed_renamed_id_map)
                        self._set_ui_enabled(True)
                        self.refresh_tree()
                    else:
                        self._set_ui_enabled(True)
                    self.update_states()
        elif not self._is_cancelled and run_id == self._run_id:
            next_delay = 15 if (hit_tick_limit or fill_hit_budget) else 50
            self._check_queue_job = self.root.after(
                next_delay, lambda: self.check_queue(total, opts, run_id, result_q, prep_q)
            )

    @staticmethod
    def _resolve_item_mime(item, basename=None):
        return _resolve_item_mime_pure(item, basename=basename)

    def _resolve_staged_renames(self):
        """安全消解改名冲突：禁止复用旧 ID 与历史已删路径，校验 MIME 兼容性及旧版 addfile 重名风险"""
        if not getattr(self, '_manifest_inventory_complete', False):
            raise RuntimeError("Manifest ID 与 Bookpath 收集未完成或已失败，禁止生成新条目。")
        (
            self.staged_add_delete,
            self.staged_id_map,
            self.staged_href_map,
            self.staged_bookpath_map,
            self._existing_ids,
            self._existing_bookpaths,
        ) = _resolve_rename_plan_pure(
            self.staged_renames,
            self._existing_ids,
            self._existing_bookpaths,
            self._session_deleted_bookpaths,
            has_addbookpath=hasattr(self.bk, 'addbookpath'),
        )

    def _commit_all_staged_changes(self):
        """两阶段原子提交：先完成全部只读预检（含原地覆盖、改名冲突与 EPUB 3 属性能力校验），全部通过后再写入 self.bk"""
        self._commit_wrote_bk = False
        if self._is_cancelled or (getattr(self, '_run_cancel_event', None) is not None and self._run_cancel_event.is_set()):
            return
        if getattr(self, '_current_opts', {}).get('batch_rename') and not getattr(self, '_rename_scan_complete', False):
            raise RuntimeError("全书引用收集不完整，禁止进入重命名提交阶段。")
        if self.staged_renames and not getattr(self, '_manifest_inventory_complete', False):
            raise RuntimeError("Manifest ID 与 Bookpath 收集不完整，禁止进入重命名提交阶段。")

        # 阶段一：全量只读预检（绝不修改 self.bk）
        for item in self.staged_inplace:
            tp = item.get('temp_path')
            has_valid_temp = bool(tp and os.path.exists(tp) and os.path.getsize(tp) > 0)
            has_valid_mem = bool(item.get('data'))
            if not has_valid_temp and not has_valid_mem:
                raise RuntimeError(f"未找到待覆盖图片 '{item['id']}' 的有效非空字节数据")

        rename_plan = None
        if self.staged_renames:
            if self._cached_html_contents is None:
                self._cached_html_contents = self._get_html_and_svg_contents(strict=True)
            if self._cached_css_contents is None:
                self._cached_css_contents = self._get_css_contents(strict=True)
            self._resolve_staged_renames()
            rename_plan = self._prepare_renames_and_refs()

        # 阶段二：全部预检通过后执行实际容器写入
        self._commit_wrote_bk = True
        for item in self.staged_inplace:
            data = self._read_staged_bytes(item)
            if not data:
                raise RuntimeError(f"未找到待覆盖图片 '{item['id']}' 的有效非空字节数据")
            self.bk.writefile(item['id'], data)
            item['data'] = None
            self.has_modified = True
            self.success_count += 1

        if rename_plan is not None:
            self._execute_renames_and_refs(rename_plan)

    @staticmethod
    def _normalize_manifest_attr(val):
        if val is None:
            return None
        s = str(val).strip()
        return s if s else None

    def _iter_manifest_epub3_snapshot(self):
        """
        fail-closed 遍历全书 Manifest 并收集每个条目的 mime / properties / fallback / overlay。
        返回: {manifest_id: {'mime': ..., 'properties': ..., 'fallback': ..., 'overlay': ...}}
        """
        snapshot = {}
        has_mime = hasattr(self.bk, 'id_to_mime')
        has_props = hasattr(self.bk, 'id_to_properties')
        has_fb = hasattr(self.bk, 'id_to_fallback')
        has_ov = hasattr(self.bk, 'id_to_overlay')

        def _norm_mime(val):
            norm = self._normalize_manifest_attr(val)
            return norm.lower() if norm else None

        if hasattr(self.bk, 'manifest_epub3_iter'):
            entries = list(self.bk.manifest_epub3_iter())
            for entry in entries:
                mid = entry[0]
                raw_mime = entry[2] if len(entry) >= 3 and entry[2] else (self.bk.id_to_mime(mid) if has_mime else None)
                props = self._normalize_manifest_attr(entry[3]) if len(entry) >= 4 else (
                    self._normalize_manifest_attr(self.bk.id_to_properties(mid)) if has_props else None
                )
                fb = self._normalize_manifest_attr(entry[4]) if len(entry) >= 5 else (
                    self._normalize_manifest_attr(self.bk.id_to_fallback(mid)) if has_fb else None
                )
                ov = self._normalize_manifest_attr(entry[5]) if len(entry) >= 6 else (
                    self._normalize_manifest_attr(self.bk.id_to_overlay(mid)) if has_ov else None
                )
                snapshot[mid] = {'mime': _norm_mime(raw_mime), 'properties': props, 'fallback': fb, 'overlay': ov}
        else:
            entries = list(self.bk.manifest_iter())
            for entry in entries:
                mid = entry[0]
                raw_mime = entry[2] if len(entry) >= 3 and entry[2] else (self.bk.id_to_mime(mid) if has_mime else None)
                props = self._normalize_manifest_attr(self.bk.id_to_properties(mid)) if has_props else None
                fb = self._normalize_manifest_attr(self.bk.id_to_fallback(mid)) if has_fb else None
                ov = self._normalize_manifest_attr(self.bk.id_to_overlay(mid)) if has_ov else None
                snapshot[mid] = {'mime': _norm_mime(raw_mime), 'properties': props, 'fallback': fb, 'overlay': ov}
        return snapshot

    @staticmethod
    def _validate_fallback_acyclic(fallback_graph, stage="校验"):
        """对完整 Manifest fallback 有向图执行三色 DFS 环检测，发现任何循环立即抛出异常"""
        state = {}  # 0=未访问, 1=访问中, 2=已完成
        for start in fallback_graph:
            if state.get(start, 0) != 0:
                continue
            path = []
            path_index = {}
            cur = start
            while cur is not None:
                st = state.get(cur, 0)
                if st == 1:
                    cycle_start = path_index[cur]
                    cycle_chain = " -> ".join(path[cycle_start:] + [cur])
                    raise RuntimeError(
                        f"EPUB 3 Manifest fallback 存在循环引用（{stage}）：{cycle_chain}，已中止提交。"
                    )
                if st == 2:
                    break
                state[cur] = 1
                path_index[cur] = len(path)
                path.append(cur)
                cur = fallback_graph.get(cur)
            for node in path:
                state[node] = 2

    def _set_and_verify_manifest_attrs(self, item_id, label, props, fallback, overlay):
        """
        回写 EPUB 3 Manifest 属性并严格校验结果。
        任何回写失败或读回校验不一致均必须抛出异常，严禁静默吞错。
        """
        if not hasattr(self.bk, 'set_manifest_epub3_attributes'):
            raise RuntimeError(
                f"条目 '{label}' (ID: {item_id}) 无法回写 EPUB 3 Manifest 属性：缺少 set_manifest_epub3_attributes 接口。"
            )
        try:
            self.bk.set_manifest_epub3_attributes(
                item_id,
                properties=props,
                fallback=fallback,
                overlay=overlay
            )
        except TypeError:
            self.bk.set_manifest_epub3_attributes(item_id, props, fallback, overlay)
        except Exception as err:
            raise RuntimeError(
                f"回写条目 '{label}' (ID: {item_id}) 的 EPUB 3 Manifest 属性失败: {err}"
            ) from err

        lost_attrs = []
        if props is not None or hasattr(self.bk, 'id_to_properties'):
            actual_p = self._normalize_manifest_attr(self.bk.id_to_properties(item_id)) if hasattr(self.bk, 'id_to_properties') else None
            if actual_p != props:
                lost_attrs.append(f"properties 期望={props!r} 实际={actual_p!r}")
        if fallback is not None or hasattr(self.bk, 'id_to_fallback'):
            actual_f = self._normalize_manifest_attr(self.bk.id_to_fallback(item_id)) if hasattr(self.bk, 'id_to_fallback') else None
            if actual_f != fallback:
                lost_attrs.append(f"fallback 期望={fallback!r} 实际={actual_f!r}")
        if overlay is not None or hasattr(self.bk, 'id_to_overlay'):
            actual_o = self._normalize_manifest_attr(self.bk.id_to_overlay(item_id)) if hasattr(self.bk, 'id_to_overlay') else None
            if actual_o != overlay:
                lost_attrs.append(f"media-overlay 期望={overlay!r} 实际={actual_o!r}")
        if lost_attrs:
            raise RuntimeError(
                f"条目 '{label}' (ID: {item_id}) 回写 EPUB 3 Manifest 属性后校验不一致 ({'; '.join(lost_attrs)})，已中止提交。"
            )

    def _verify_final_manifest_integrity(self):
        """最终遍历全书 Manifest，验证所有 fallback / overlay 指向有效条目且 fallback 图无循环"""
        final_snapshot = self._iter_manifest_epub3_snapshot()
        final_ids = set(final_snapshot.keys())
        final_fallback_graph = {}

        for mid, attrs in final_snapshot.items():
            fb = attrs['fallback']
            ov = attrs['overlay']
            if fb is not None:
                if fb not in final_ids or fb == mid or fb in self._session_deleted_ids:
                    raise RuntimeError(
                        f"最终 Manifest 校验失败：条目 '{mid}' 的 fallback='{fb}' 未指向有效条目。"
                    )
                final_fallback_graph[mid] = fb
            if ov is not None:
                if ov not in final_ids or ov == mid or ov in self._session_deleted_ids:
                    raise RuntimeError(
                        f"最终 Manifest 校验失败：条目 '{mid}' 的 media-overlay='{ov}' 未指向有效条目。"
                    )
                ov_mime = final_snapshot[ov].get('mime')
                if ov_mime != 'application/smil+xml':
                    raise RuntimeError(
                        f"最终 Manifest 校验失败：条目 '{mid}' 的 media-overlay='{ov}' 目标 MIME 为 {ov_mime!r}，必须为 'application/smil+xml'。"
                    )

        self._validate_fallback_acyclic(final_fallback_graph, stage="最终全量验证")

    def _prepare_renames_and_refs(self):
        """阶段一只读预检：读取仅改名原图字节、校验安全不变式、构建 EPUB 3 属性迁移计划及写入接口能力预检（不修改 self.bk）"""
        # 1. 对于仅改名未重编码的图片，删除前先读出原字节（优先转存唯一临时文件，失败回退内存）
        for item in self.staged_add_delete:
            if item['temp_path'] is None and item['data'] is None:
                orig_bytes = self.bk.readfile(item['id'])
                if not orig_bytes:
                    raise RuntimeError(f"未找到待重命名图片 '{item['id']}' 的有效非空原始数据")
                tmp_path = self._write_temp_bytes(orig_bytes, prefix="orig_")
                if tmp_path is not None:
                    item['temp_path'] = tmp_path
                else:
                    item['data'] = orig_bytes

        # 2. 分类处理：若目标路径与本批次待释放的旧路径相同（如原书已有 p001..p006），
        #    必须复用该旧 manifest 条目并以 writefile 原地覆写，严禁在同一 Sigil 插件事务中对同一路径先 deletefile 再 addbookpath/addfile
        #    （否则 Sigil PluginRunner 会将刚新增的同名文件误删，导致图片无法打开）。
        old_bp_to_item = {item['old_bookpath'].lower(): item for item in self.staged_add_delete}
        reuse_inplace_items = []
        truly_new_items = []
        reused_old_ids = set()

        for item in self.staged_add_delete:
            target_mime = normalize_image_mime(self._resolve_item_mime(item, item['new_basename']))
            occupant = old_bp_to_item.get(item['new_bookpath'].lower())
            occupant_mime = normalize_image_mime(
                occupant.get('old_mime') or get_image_mime(occupant['old_bookpath'])
            ) if occupant is not None else ''
            if (
                occupant is not None
                and occupant['id'] not in reused_old_ids
                and occupant_mime == target_mime
            ):
                reused_old_ids.add(occupant['id'])
                reuse_inplace_items.append((item, occupant))
            else:
                truly_new_items.append(item)

        # 2.5 提交前强制安全不变式校验（在修改 self.bk 之前拦截任何潜在覆盖/丢失风险）
        to_delete_items = [it for it in self.staged_add_delete if it['id'] not in reused_old_ids]
        delete_ids = {it['id'] for it in to_delete_items}
        delete_bps_low = {it['old_bookpath'].lower() for it in to_delete_items}
        add_ids = {it['new_id'] for it in truly_new_items}
        add_bps_list = [it['new_bookpath'].lower() for it in truly_new_items]
        add_bps_low = set(add_bps_list)

        if not delete_ids.isdisjoint(reused_old_ids):
            raise RuntimeError(f"提交安全校验失败：待删除与原地复用 ID 冲突 ({delete_ids & reused_old_ids})")
        if not delete_ids.isdisjoint(add_ids):
            raise RuntimeError(f"提交安全校验失败：待删除与新增 ID 冲突 ({delete_ids & add_ids})")
        if not delete_bps_low.isdisjoint(add_bps_low):
            raise RuntimeError(f"提交安全校验失败：待删除与新增路径冲突 ({delete_bps_low & add_bps_low})")
        if len(add_bps_list) != len(add_bps_low):
            raise RuntimeError("提交安全校验失败：新增目标路径存在重复")
        if not add_bps_low.isdisjoint(self._session_deleted_bookpaths):
            raise RuntimeError(f"提交安全校验失败：新增路径与本会话历史已删路径冲突 ({add_bps_low & self._session_deleted_bookpaths})")
        if not add_ids.isdisjoint(self._session_deleted_ids):
            raise RuntimeError(f"提交安全校验失败：新增 ID 与本会话历史已删 ID 冲突 ({add_ids & self._session_deleted_ids})")
        for it in self.staged_add_delete:
            tp = it.get('temp_path')
            has_valid_temp = bool(tp and os.path.exists(tp) and os.path.getsize(tp) > 0)
            has_valid_mem = bool(it.get('data'))
            if not has_valid_temp and not has_valid_mem:
                raise RuntimeError(f"提交安全校验失败：图片 '{it['id']}' 暂存数据为空，已中止写入")

        # 2.6 提交前构建全批次统一 ID 映射，校验所有条目（新条目、原地复用条目、未重命名条目）的 fallback / overlay 有效性及无环性
        unified_id_map = dict(self.staged_id_map)
        for item, occupant in reuse_inplace_items:
            unified_id_map[item['id']] = occupant['id']
        self.staged_id_map = dict(unified_id_map)

        manifest_snapshot = self._iter_manifest_epub3_snapshot()
        valid_manifest_ids = (set(manifest_snapshot.keys()) - delete_ids - self._session_deleted_ids) | add_ids

        def _remap_attr_id(raw_val):
            norm = self._normalize_manifest_attr(raw_val)
            if not norm:
                return None
            return unified_id_map.get(norm, norm)

        # 计算三类条目的目标属性：新条目、原地复用条目、以及引用了被替换 ID 的未重命名条目
        expected_fallback_graph = {}
        expected_overlay_map = {}

        new_item_targets = []
        for item in truly_new_items:
            target_id = item['new_id']
            props = self._normalize_manifest_attr(item.get('properties'))
            remapped_fb = _remap_attr_id(item.get('fallback'))
            remapped_ov = _remap_attr_id(item.get('overlay'))
            new_item_targets.append((item, props, remapped_fb, remapped_ov))
            if remapped_fb:
                expected_fallback_graph[target_id] = remapped_fb
            if remapped_ov:
                expected_overlay_map[target_id] = remapped_ov

        reuse_item_targets = []
        reuse_needs_attr_write = False
        for item, occupant in reuse_inplace_items:
            reuse_id = occupant['id']
            props = self._normalize_manifest_attr(item.get('properties'))
            remapped_fb = _remap_attr_id(item.get('fallback'))
            remapped_ov = _remap_attr_id(item.get('overlay'))
            occ_props = self._normalize_manifest_attr(occupant.get('properties'))
            occ_fb = self._normalize_manifest_attr(occupant.get('fallback'))
            occ_ov = self._normalize_manifest_attr(occupant.get('overlay'))
            needs_write = (props != occ_props) or (remapped_fb != occ_fb) or (remapped_ov != occ_ov)
            if needs_write:
                reuse_needs_attr_write = True
            reuse_item_targets.append((item, occupant, props, remapped_fb, remapped_ov, needs_write))
            if remapped_fb:
                expected_fallback_graph[reuse_id] = remapped_fb
            if remapped_ov:
                expected_overlay_map[reuse_id] = remapped_ov

        # 检查所有未被重命名的 Manifest 条目：若其 fallback / overlay 引用了本批次被替换的 ID，必须同步重映射
        unchanged_attr_updates = []
        for mid, attrs in manifest_snapshot.items():
            if mid in delete_ids or mid in reused_old_ids or mid in add_ids:
                continue
            cur_props = attrs['properties']
            cur_fb = attrs['fallback']
            cur_ov = attrs['overlay']
            new_fb = _remap_attr_id(cur_fb)
            new_ov = _remap_attr_id(cur_ov)
            if new_fb != cur_fb or new_ov != cur_ov:
                unchanged_attr_updates.append((mid, cur_props, new_fb, new_ov))
            if new_fb:
                expected_fallback_graph[mid] = new_fb
            if new_ov:
                expected_overlay_map[mid] = new_ov

        if (reuse_needs_attr_write or unchanged_attr_updates) and not hasattr(self.bk, 'set_manifest_epub3_attributes'):
            raise RuntimeError(
                "EPUB 3 Manifest 属性迁移失败：当前 Sigil 接口缺少 set_manifest_epub3_attributes，"
                "无法更新原地复用条目或未重命名条目的 fallback/overlay/properties 属性，已中止提交。"
            )

        # 预检新建条目的 EPUB 3 属性回写能力（避免先删旧图再在 Step 4c 失败触发半提交）
        has_set_epub3_attrs = hasattr(self.bk, 'set_manifest_epub3_attributes')
        has_addbookpath = hasattr(self.bk, 'addbookpath')
        has_addfile = hasattr(self.bk, 'addfile')
        is_standard = hasattr(self.bk, 'epub_is_standard') and self.bk.epub_is_standard()
        default_img_folder = ""
        if is_standard and hasattr(self.bk, 'group_to_folders'):
            try:
                img_folders = self.bk.group_to_folders('Images')
                if img_folders:
                    default_img_folder = normalize_bookpath(img_folders[0])
            except Exception:
                pass

        addfile_sig_params = set()
        if has_addfile:
            try:
                addfile_sig_params = set(inspect.signature(self.bk.addfile).parameters.keys())
            except (TypeError, ValueError):
                pass
        addbp_sig_params = set()
        if has_addbookpath:
            try:
                addbp_sig_params = set(inspect.signature(self.bk.addbookpath).parameters.keys())
            except (TypeError, ValueError):
                pass

        if not has_set_epub3_attrs:
            for item, props, remapped_fb, remapped_ov in new_item_targets:
                if not (props or remapped_fb or remapped_ov):
                    continue
                item_dir = posixpath.dirname(normalize_bookpath(item['new_bookpath']))
                use_addfile = has_addfile and (
                    not has_addbookpath
                    or (is_standard and bool(default_img_folder) and item_dir == default_img_folder)
                )
                sig_params = addfile_sig_params if use_addfile else addbp_sig_params
                missing = []
                if props and 'properties' not in sig_params:
                    missing.append('properties')
                if remapped_fb and 'fallback' not in sig_params:
                    missing.append('fallback')
                if remapped_ov and 'overlay' not in sig_params:
                    missing.append('overlay')
                if missing:
                    raise RuntimeError(
                        f"EPUB 3 Manifest 属性迁移失败：条目 '{item['new_bookpath']}' 需要保留 {', '.join(missing)}，"
                        f"但当前 Sigil 写入接口不支持该参数且缺少 set_manifest_epub3_attributes，已中止提交。"
                    )

        for mid, fb_id in expected_fallback_graph.items():
            if fb_id not in valid_manifest_ids or fb_id == mid:
                raise RuntimeError(
                    f"EPUB 3 Manifest 属性迁移失败：条目 '{mid}' 引用的 fallback ID '{fb_id}' 无效或指向自身，已中止提交。"
                )
        expected_mime_map = {
            mid: attrs.get('mime')
            for mid, attrs in manifest_snapshot.items()
            if mid not in delete_ids and mid not in self._session_deleted_ids
        }
        for item, _props, _fb, _ov in new_item_targets:
            resolved_m = self._resolve_item_mime(item, item['new_basename'])
            expected_mime_map[item['new_id']] = resolved_m.strip().lower() if resolved_m else None

        for mid, ov_id in expected_overlay_map.items():
            if ov_id not in valid_manifest_ids or ov_id == mid:
                raise RuntimeError(
                    f"EPUB 3 Manifest 属性迁移失败：条目 '{mid}' 引用的 media-overlay ID '{ov_id}' 无效或指向自身，已中止提交。"
                )
            ov_mime = expected_mime_map.get(ov_id)
            if ov_mime != 'application/smil+xml':
                raise RuntimeError(
                    f"EPUB 3 Manifest 属性迁移失败：条目 '{mid}' 引用的 media-overlay ID '{ov_id}' 目标 MIME 为 {ov_mime!r}，必须为 'application/smil+xml'，已中止提交。"
                )

        self._validate_fallback_acyclic(expected_fallback_graph, stage="提交前预检")

        return {
            'to_delete_items': to_delete_items,
            'reuse_item_targets': reuse_item_targets,
            'new_item_targets': new_item_targets,
            'unchanged_attr_updates': unchanged_attr_updates,
            'has_set_epub3_attrs': has_set_epub3_attrs,
            'has_addbookpath': has_addbookpath,
            'has_addfile': has_addfile,
            'is_standard': is_standard,
            'default_img_folder': default_img_folder,
            'addfile_sig_params': addfile_sig_params,
            'addbp_sig_params': addbp_sig_params,
        }

    def _commit_renames_and_refs(self):
        """兼容入口：依次执行改名预检与提交"""
        plan = self._prepare_renames_and_refs()
        self._execute_renames_and_refs(plan)

    def _execute_renames_and_refs(self, plan):
        """阶段二：按已通过校验的计划提交改名/格式转换图片并更新全书 HTML/CSS/SVG 引用与 OPF 元数据"""
        to_delete_items = plan['to_delete_items']
        reuse_item_targets = plan['reuse_item_targets']
        new_item_targets = plan['new_item_targets']
        unchanged_attr_updates = plan['unchanged_attr_updates']
        has_set_epub3_attrs = plan['has_set_epub3_attrs']
        has_addbookpath = plan['has_addbookpath']
        has_addfile = plan['has_addfile']
        is_standard = plan['is_standard']
        default_img_folder = plan['default_img_folder']
        addfile_sig_params = plan['addfile_sig_params']
        addbp_sig_params = plan['addbp_sig_params']

        # 3. 仅删除未被复用的旧文件（保证 deleted 与 added/modified 路径集合完全不相交）
        self.has_modified = True
        for item in to_delete_items:
            self.bk.deletefile(item['id'])
            self._session_deleted_ids.add(item['id'])
            self._session_deleted_bookpaths.add(item['old_bookpath'].lower())

        # 4a. 对复用旧路径的条目先执行原地 writefile 覆写（EPUB 3 属性延后至 4c，确保所有新建目标 ID 已入 Manifest）
        for item, occupant, _props, _remapped_fb, _remapped_ov, _needs_write in reuse_item_targets:
            data = self._read_staged_bytes(item)
            if not data:
                raise RuntimeError(f"未找到新图片 '{item['new_basename']}' 的有效非空字节数据")
            reuse_id = occupant['id']
            self.bk.writefile(reuse_id, data)

            self.staged_href_map[item['old_href']] = occupant['old_href']
            self.staged_bookpath_map[item['old_bookpath']] = occupant['old_bookpath']
            item['data'] = None
            self.success_count += 1

        # 4b. 逐个流式添加全新路径的新文件；若支持 set_manifest_epub3_attributes 则延后到 4c 统一写入 fallback/overlay，
        #     否则按 fallback 依赖迭代式拓扑序（目标条目优先于引用方，避免深层链触发 RecursionError）添加。
        ordered_new_item_targets = new_item_targets
        if len(new_item_targets) > 1:
            new_id_to_entry = {entry[0]['new_id']: entry for entry in new_item_targets}
            topo_ordered = []
            visited_new = set()
            for entry in new_item_targets:
                start_id = entry[0]['new_id']
                if start_id in visited_new:
                    continue
                stack = [(start_id, False)]
                while stack:
                    nid, expanded = stack.pop()
                    if expanded:
                        topo_ordered.append(new_id_to_entry[nid])
                        continue
                    if nid in visited_new or nid not in new_id_to_entry:
                        continue
                    visited_new.add(nid)
                    stack.append((nid, True))
                    fb_dep = new_id_to_entry[nid][2]
                    if fb_dep and fb_dep in new_id_to_entry and fb_dep not in visited_new:
                        stack.append((fb_dep, False))
            ordered_new_item_targets = topo_ordered

        for item, props, remapped_fb, remapped_ov in ordered_new_item_targets:
            data = self._read_staged_bytes(item)
            if not data:
                raise RuntimeError(f"未找到新图片 '{item['new_basename']}' 的有效非空字节数据")
            mime_type = self._resolve_item_mime(item, item['new_basename'])

            new_id = item['new_id']
            item_dir = posixpath.dirname(normalize_bookpath(item['new_bookpath']))

            use_addfile = has_addfile and (
                not has_addbookpath
                or (
                    is_standard
                    and bool(default_img_folder)
                    and item_dir == default_img_folder
                    and bool(props or remapped_fb or remapped_ov)
                    and not has_set_epub3_attrs
                )
            )
            defer_relational_attrs = has_set_epub3_attrs and bool(remapped_fb or remapped_ov)
            if use_addfile:
                addfile_kwargs = {'mime': mime_type} if mime_type else {}
                if props and 'properties' in addfile_sig_params:
                    addfile_kwargs['properties'] = props
                if not defer_relational_attrs:
                    if remapped_fb and 'fallback' in addfile_sig_params:
                        addfile_kwargs['fallback'] = remapped_fb
                    if remapped_ov and 'overlay' in addfile_sig_params:
                        addfile_kwargs['overlay'] = remapped_ov
                self.bk.addfile(new_id, item['new_basename'], data, **addfile_kwargs)
            else:
                addbp_kwargs = {'mime': mime_type} if mime_type else {}
                if props and 'properties' in addbp_sig_params:
                    addbp_kwargs['properties'] = props
                if not defer_relational_attrs:
                    if remapped_fb and 'fallback' in addbp_sig_params:
                        addbp_kwargs['fallback'] = remapped_fb
                    if remapped_ov and 'overlay' in addbp_sig_params:
                        addbp_kwargs['overlay'] = remapped_ov

                self.bk.addbookpath(new_id, item['new_bookpath'], data, **addbp_kwargs)

            # 以 Sigil 实际写入后的 href / bookpath 为准回填映射，防止旧版回退 addfile 时目录变化导致引用失配
            try:
                actual_href = self.bk.id_to_href(new_id)
                if actual_href:
                    self.staged_href_map[item['old_href']] = normalize_manifest_href(actual_href)
            except Exception:
                pass
            if hasattr(self.bk, 'id_to_bookpath'):
                try:
                    actual_bp = self.bk.id_to_bookpath(new_id)
                    if actual_bp:
                        self.staged_bookpath_map[item['old_bookpath']] = normalize_bookpath(actual_bp)
                except Exception:
                    pass

            item['data'] = None
            self.success_count += 1

        # 4c. 所有目标条目均已写入 Manifest 后，统一回写并严格校验三类条目的 EPUB 3 属性（原地复用、新建条目、未重命名条目）
        for _item, occupant, props, remapped_fb, remapped_ov, needs_write in reuse_item_targets:
            if needs_write:
                self._set_and_verify_manifest_attrs(
                    occupant['id'],
                    occupant['old_bookpath'],
                    props,
                    remapped_fb,
                    remapped_ov
                )

        for item, props, remapped_fb, remapped_ov in ordered_new_item_targets:
            if props or remapped_fb or remapped_ov:
                new_id = item['new_id']
                cur_p = self._normalize_manifest_attr(self.bk.id_to_properties(new_id)) if hasattr(self.bk, 'id_to_properties') else None
                cur_f = self._normalize_manifest_attr(self.bk.id_to_fallback(new_id)) if hasattr(self.bk, 'id_to_fallback') else None
                cur_o = self._normalize_manifest_attr(self.bk.id_to_overlay(new_id)) if hasattr(self.bk, 'id_to_overlay') else None
                if cur_p != props or cur_f != remapped_fb or cur_o != remapped_ov:
                    self._set_and_verify_manifest_attrs(
                        new_id,
                        item['new_bookpath'],
                        props,
                        remapped_fb,
                        remapped_ov
                    )

        for mid, cur_props, new_fb, new_ov in unchanged_attr_updates:
            self._set_and_verify_manifest_attrs(mid, mid, cur_props, new_fb, new_ov)

        # 4d. 最终遍历全书 Manifest 验证所有 fallback / overlay 指向有效条目，并再次验证 fallback 图不存在循环
        self._verify_final_manifest_integrity()

        # 5. 更新全书 HTML / CSS / SVG 引用与 OPF 元数据
        if self.staged_href_map:
            self._update_all_references()

    def _update_all_references(self):
        """直接更新全书 HTML / CSS / SVG 中的图片路径引用与 OPF 封面 ID"""
        href_map_lower = {}
        for k, v in self.staged_href_map.items():
            kl = k.lower()
            href_map_lower[kl] = None if kl in href_map_lower else v

        bookpath_map_lower = {}
        for k, v in self.staged_bookpath_map.items():
            kl = k.lower()
            bookpath_map_lower[kl] = None if kl in bookpath_map_lower else v

        def _lookup_href(norm_p):
            res = self.staged_href_map.get(norm_p)
            if res is not None:
                return res
            res = href_map_lower.get(norm_p.lower())
            if res is not None:
                return res
            if norm_p.startswith('../'):
                trimmed = norm_p
                while trimmed.startswith('../'):
                    trimmed = trimmed[3:]
                res = self.staged_href_map.get(trimmed)
                if res is not None:
                    return res
                return href_map_lower.get(trimmed.lower())
            return None

        def _lookup_bookpath(norm_p):
            res = self.staged_bookpath_map.get(norm_p)
            if res is not None:
                return res
            return bookpath_map_lower.get(norm_p.lower())

        def _resolve_new_url(raw_url, current_file_href, is_css=False, allow_xml_entities=True):
            is_root_abs = raw_url.strip().startswith('/')
            _, raw_extra_suffix = split_url_suffix(raw_url)
            norm_path, _ = normalize_epub_path(current_file_href, raw_url, is_css=is_css, allow_xml_entities=allow_xml_entities)
            if not norm_path:
                return raw_url
            if is_root_abs:
                new_bp = _lookup_bookpath(norm_path)
                if new_bp:
                    return '/' + quote(new_bp, safe='/') + raw_extra_suffix
                new_h = _lookup_href(norm_path)
                if new_h:
                    return '/' + quote(new_h, safe='/') + raw_extra_suffix
                return raw_url
            new_href = _lookup_href(norm_path)
            if new_href:
                new_rel_path = get_relative_epub_path(current_file_href, new_href)
                return quote(new_rel_path, safe='/') + raw_extra_suffix
            return raw_url

        def _rewrite_srcset_val(srcset_val, current_file_href):
            if not srcset_val:
                return srcset_val
            parsed = parse_srcset_candidates(srcset_val)
            if not parsed:
                return srcset_val
            new_candidates = []
            changed = False
            for raw_url, desc in parsed:
                updated_url = _resolve_new_url(raw_url, current_file_href)
                if updated_url != raw_url:
                    changed = True
                new_candidates.append(f"{updated_url} {desc}" if desc else updated_url)
            if not changed:
                return srcset_val
            return ', '.join(new_candidates)

        def _rewrite_tag_refs(tag_text, current_file_href):
            is_ref_tag = bool(_RE_REF_TAG_NAME.match(tag_text))

            def _attr_transform(attr_name, attr_val, _quote_ch):
                if not attr_val:
                    return attr_val
                attr_low = attr_name.lower()
                if is_ref_tag:
                    if _RE_IMG_REF_ATTR_NAME.match(attr_name):
                        return _resolve_new_url(attr_val, current_file_href)
                    if attr_low == 'srcset':
                        return _rewrite_srcset_val(attr_val, current_file_href)
                if attr_low == 'style' or attr_low in _SVG_URL_ATTR_NAMES:
                    return rewrite_css_urls(attr_val, lambda u: _resolve_new_url(u, current_file_href, is_css=True, allow_xml_entities=True), allow_xml_entities=True)
                return attr_val

            return rewrite_tag_attributes(tag_text, _attr_transform)

        def _make_html_token_rewriter(src_text, current_file_href):
            def _rewriter(kind, start, end, extra):
                if kind == 'style':
                    body_start, body_end = extra
                    style_body = src_text[body_start:body_end]
                    allow_entities = '<![CDATA[' not in style_body
                    new_body = rewrite_css_urls(
                        style_body,
                        lambda u: _resolve_new_url(u, current_file_href, is_css=True, allow_xml_entities=allow_entities),
                        allow_xml_entities=allow_entities
                    )
                    if new_body != style_body:
                        return f"{src_text[start:body_start]}{new_body}{src_text[body_end:end]}"
                    return None
                if kind == 'tag':
                    orig_tag = src_text[start:end]
                    new_tag = _rewrite_tag_refs(orig_tag, current_file_href)
                    return new_tag if new_tag != orig_tag else None
                return None
            return _rewriter

        # 复用已缓存的 HTML / SVG 内容，避免重复读盘（未缓存时采用 fail-closed 严格读取）
        html_svg_items = self._cached_html_contents if self._cached_html_contents is not None else self._get_html_and_svg_contents(strict=True)
        for file_id, file_href, text, is_bytes in html_svg_items:
            new_text = rewrite_html_tokens(text, _make_html_token_rewriter(text, file_href))

            if new_text != text:
                new_text = update_xml_encoding_header(new_text, "utf-8")
                self.bk.writefile(file_id, new_text.encode('utf-8') if is_bytes else new_text)

        # 复用已通过 Fail-Closed 预检并缓存的外部 CSS 内容，避免提交阶段临时读取失败导致半提交
        css_items = self._cached_css_contents if self._cached_css_contents is not None else self._get_css_contents(strict=True)
        for css_id, css_href, text, is_bytes in css_items:
            if not text:
                continue
            new_text = rewrite_css_urls(text, lambda u, h=css_href: _resolve_new_url(u, h, is_css=True, allow_xml_entities=False))

            if new_text != text:
                new_text = update_css_charset_header(new_text, "utf-8")
                self.bk.writefile(css_id, new_text.encode('utf-8') if is_bytes else new_text)

        if self.staged_id_map:
            metadata = self.bk.getmetadataxml()
            if metadata:
                def _meta_token_replacer(m):
                    if m.group('comment') is not None:
                        return m.group(0)
                    tag = m.group(0)
                    attrs = {k.lower(): v for k, v, _, _, _ in iter_tag_attributes(tag)}
                    is_cover_meta = (attrs.get('name', '').strip().lower() == 'cover')
                    has_refines = ('refines' in attrs)
                    if not is_cover_meta and not has_refines:
                        return tag

                    def _meta_attr_transform(attr_name, attr_val, _quote_ch):
                        low = attr_name.lower()
                        if is_cover_meta and low == 'content':
                            stripped_val = attr_val.strip()
                            if stripped_val in self.staged_id_map:
                                return self.staged_id_map[stripped_val]
                        if low == 'refines':
                            stripped_val = attr_val.strip()
                            if stripped_val.startswith('#'):
                                ref_id = stripped_val[1:]
                                if ref_id in self.staged_id_map:
                                    return f"#{self.staged_id_map[ref_id]}"
                        return attr_val

                    return rewrite_tag_attributes(tag, _meta_attr_transform)

                meta_token_re = re.compile(
                    r'(?P<comment><!--.*?-->)|' + _RE_META_TAG.pattern,
                    re.IGNORECASE | re.DOTALL
                )
                new_metadata = meta_token_re.sub(_meta_token_replacer, metadata)

                if new_metadata != metadata:
                    self.bk.setmetadataxml(new_metadata)

        # 同步更新 EPUB 2 OPF <guide> 中直接指向已改名/转格式图片的 href（例如未保护封面被转格式时）
        if self.staged_href_map and hasattr(self.bk, 'setguide') and (hasattr(self.bk, 'getguide') or hasattr(self.bk, 'guide_iter')):
            try:
                guide_entries = list(self.bk.getguide()) if hasattr(self.bk, 'getguide') else list(self.bk.guide_iter())
            except Exception:
                guide_entries = []
            if guide_entries:
                new_guide = []
                guide_changed = False
                for entry in guide_entries:
                    if not entry or len(entry) < 3:
                        continue
                    gtype, gtitle, ghref = entry[0], entry[1], entry[2]
                    updated_ghref = ghref
                    if ghref:
                        clean_ghref, gsuffix = split_url_suffix(ghref)
                        norm_ghref = normalize_manifest_href(clean_ghref)
                        mapped_ghref = _lookup_href(norm_ghref) if norm_ghref else None
                        if mapped_ghref and mapped_ghref != norm_ghref:
                            updated_ghref = mapped_ghref + gsuffix
                            guide_changed = True
                    new_guide.append((gtype, gtitle, updated_ghref))
                if guide_changed:
                    self.bk.setguide(new_guide)

        # 同步更新 OPF <spine> 中直接引用被替换图片 ID 的罕见固定版式条目，防止产生悬空 idref
        changed_ids = {k: v for k, v in self.staged_id_map.items() if k != v}
        if changed_ids:
            if hasattr(self.bk, 'getspine_epub3') and hasattr(self.bk, 'setspine_epub3'):
                spine_entries = list(self.bk.getspine_epub3())
                new_spine = []
                spine_changed = False
                for entry in spine_entries:
                    if not entry or len(entry) < 3:
                        continue
                    sid, slinear, sprops = entry[0], entry[1], entry[2]
                    if sid in changed_ids:
                        sid = changed_ids[sid]
                        spine_changed = True
                    new_spine.append((sid, slinear, sprops))
                if spine_changed:
                    self.bk.setspine_epub3(new_spine)
            elif hasattr(self.bk, 'getspine') and hasattr(self.bk, 'setspine'):
                spine_entries = list(self.bk.getspine())
                new_spine = []
                spine_changed = False
                for entry in spine_entries:
                    if not entry or len(entry) < 2:
                        continue
                    sid = entry[0]
                    slinear = entry[1]
                    if sid in changed_ids:
                        sid = changed_ids[sid]
                        spine_changed = True
                    new_spine.append((sid, slinear))
                if spine_changed:
                    self.bk.setspine(new_spine)

    def _show_error_summary(self):
        if not self.error_details or self._is_cancelled:
            return

        err_win = tk.Toplevel(self.root)
        err_win.title("⚠️ 插件处理异常汇总")
        err_win.configure(background=self.theme['bg'])
        err_w = self._sc(680)
        err_h = self._sc(440)
        err_win.geometry(f"{err_w}x{err_h}")
        err_win.minsize(self._sc(550), self._sc(320))
        err_win.transient(self.root)
        err_win.grab_set()

        main_f = ttk.Frame(err_win, padding=15)
        main_f.pack(fill=tk.BOTH, expand=True)

        header_text = f"执行过程中共发现 {len(self.error_details)} 项异常或警告："
        ttk.Label(main_f, text=header_text, font=(self.os_font, 10, "bold"), foreground="#e74c3c").pack(anchor=tk.W, pady=(0, 10))

        text_frame = ttk.Frame(main_f)
        text_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 12))

        txt = tk.Text(text_frame, bg=self.theme['text_bg'], fg=self.theme['text_fg'], font=(self.os_font, 9), relief=tk.SOLID, bd=1, wrap=tk.WORD)
        txt.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        sb = ttk.Scrollbar(text_frame, orient=tk.VERTICAL, command=txt.yview)
        sb.pack(side=tk.RIGHT, fill=tk.Y)
        txt.configure(yscrollcommand=sb.set)

        for idx, item in enumerate(self.error_details, 1):
            txt.insert(tk.END, f"【异常记录 {idx}】\n{item.strip()}\n\n")
        txt.config(state=tk.DISABLED)

        btn_bar = ttk.Frame(main_f)
        btn_bar.pack(fill=tk.X, side=tk.BOTTOM)

        def copy_log():
            log_content = "\n".join([f"【异常记录 {i + 1}】\n{err}" for i, err in enumerate(self.error_details)])
            err_win.clipboard_clear()
            err_win.clipboard_append(log_content)
            messagebox.showinfo("提示", "异常日志已成功复制到剪贴板！", parent=err_win)

        ttk.Button(btn_bar, text="📋 复制错误日志", command=copy_log, width=15).pack(side=tk.LEFT, padx=(0, 10))
        ttk.Button(btn_bar, text="关 闭", command=err_win.destroy, width=12).pack(side=tk.RIGHT)

        err_win.bind('<Escape>', lambda e: err_win.destroy())

        err_win.update_idletasks()
        win_x = self.root.winfo_x() + (self.root.winfo_width() - err_w) // 2
        win_y = self.root.winfo_y() + (self.root.winfo_height() - err_h) // 2
        err_win.geometry(f"+{max(0, win_x)}+{max(0, win_y)}")
        try:
            if err_win.winfo_exists():
                self.root.wait_window(err_win)
        except Exception:
            pass


def run(bk):
    """Sigil 插件标准入口函数：返回 0 提交变更，返回非 0 由 Sigil 自动丢弃全部临时变更"""
    if sys.platform == 'win32':
        try:
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass

    err_msg = check_dependencies()
    if err_msg:
        err_root = tk.Tk()
        err_root.withdraw()

        guide_win = tk.Toplevel()
        guide_win.title("⚠️ 插件环境异常")
        guide_win.geometry("600x360")

        ui_font = ("微软雅黑" if sys.platform == "win32" else "Helvetica Neue" if sys.platform == "darwin" else "sans-serif", 10)
        code_font = ("Consolas" if sys.platform == "win32" else "Menlo" if sys.platform == "darwin" else "sans-serif", 10)

        guide_win.update_idletasks()
        win_x = (guide_win.winfo_screenwidth() // 2) - 300
        win_y = (guide_win.winfo_screenheight() // 2) - 160
        guide_win.geometry(f'+{win_x}+{win_y}')

        top_frame = tk.Frame(guide_win, padx=25, pady=20)
        top_frame.pack(fill=tk.BOTH, expand=True)

        tk.Label(top_frame, text="由于缺失必要的核心组件，插件无法启动。", font=(ui_font[0], 12, "bold"), fg="#d9534f").pack(anchor=tk.W, pady=(0, 10))

        terminal_hint = (
            "请按下 Win+R 打开 [cmd] 命令行，"
            if sys.platform == "win32"
            else ("请打开 macOS [终端] (Terminal)，" if sys.platform == "darwin" else "请打开系统终端 (Terminal)，")
        )
        info_text = (
            f"具体拦截原因: {err_msg}\n\n"
            f"{terminal_hint}\n"
            f"复制并执行下方的自动修复指令将依赖装入插件目录中："
        )
        tk.Label(top_frame, text=info_text, justify=tk.LEFT, font=ui_font).pack(anchor=tk.W)

        cmd_str = f'"{sys.executable}" -m pip install Pillow --target="{str(_VENDOR_DIR)}"'

        text_box = tk.Text(top_frame, height=3, width=70, bg="#f5f6f7", font=code_font, relief=tk.FLAT)
        text_box.insert(tk.END, cmd_str)
        text_box.config(state=tk.DISABLED)
        text_box.pack(pady=15, fill=tk.X)

        def copy_cmd():
            guide_win.clipboard_clear()
            guide_win.clipboard_append(cmd_str)
            messagebox.showinfo("已复制", "命令已复制到剪贴板！\n\n请打开命令行界面右键粘贴并回车执行。\n安装完毕后重新启动本插件即可。", parent=guide_win)

        ttk.Button(top_frame, text="📋 一键复制修复指令", command=copy_cmd, padding=5).pack(pady=(5, 0))

        guide_win.wait_window()
        err_root.destroy()
        return -1

    root = None
    try:
        root = tk.Tk()
        app = CompressApp(root, bk)
        root.protocol("WM_DELETE_WINDOW", lambda: app.close_app(from_window_close=True))
        root.mainloop()
        return -1 if (app.fatal_error or app.discard_changes) else 0
    except Exception:
        print(traceback.format_exc())
        if root is not None:
            try:
                root.destroy()
            except Exception:
                pass
        return -1


if __name__ == "__main__":
    print("此脚本作为 Sigil 插件设计。请在 Sigil 环境中将其作为插件运行。")
