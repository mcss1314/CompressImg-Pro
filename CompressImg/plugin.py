#!/usr/bin/env python
# -*- coding: utf-8 -*-

import os
import sys
import queue
import threading
import traceback
import json
import re
import html
import posixpath
import tempfile
import atexit
import inspect
from io import BytesIO
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from collections import deque
from urllib.parse import unquote, quote

_PLUGIN_DIR = Path(__file__).resolve().parent
_VENDOR_DIR = _PLUGIN_DIR / "vendor"
MAX_PIXELS = 100_000_000  # 100 Megapixels 上限阈值
MAX_WORKERS = 8  # 最大并发处理线程数上限，防止多核机器批量处理大图时内存溢出
MAX_INFLIGHT_MEM_BYTES = 256 * 1024 * 1024  # 在途并发任务估算解码内存预算（256 MB）
SMALL_FILE_THRESHOLD_BYTES = 50 * 1024  # 小文件过滤阈值（50 KB）
_DLL_DIR_HANDLES = []  # 保留 Windows os.add_dll_directory 返回的句柄，防止被 GC 回收导致 DLL 搜索路径失效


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
            for item in _VENDOR_DIR.iterdir():
                if item.is_dir() and (item.name.endswith('.libs') or item.name == 'imagequant'):
                    _DLL_DIR_HANDLES.append(os.add_dll_directory(str(item)))
        except Exception:
            pass


setup_environment()

import tkinter as tk
from tkinter import ttk, messagebox, font as tkfont

# 正则匹配表达式（使用前置空白断言 (?<=\s) 严格匹配独立属性名，避免误匹配 data-src / data-href / data-srcset）
_TAG_ATTR_BODY = r'(?:[^>"\']|"[^"]*"|\'[^\']*\')*'
_RE_COVER_META_1 = re.compile(
    rf'<[a-zA-Z0-9:]*?meta\s+{_TAG_ATTR_BODY}?(?<=\s)name\s*=\s*["\']cover["\']\s+{_TAG_ATTR_BODY}?(?<=\s)content\s*=\s*["\']([^"\']+)["\']{_TAG_ATTR_BODY}>',
    re.IGNORECASE | re.DOTALL
)
_RE_COVER_META_2 = re.compile(
    rf'<[a-zA-Z0-9:]*?meta\s+{_TAG_ATTR_BODY}?(?<=\s)content\s*=\s*["\']([^"\']+)["\']\s+{_TAG_ATTR_BODY}?(?<=\s)name\s*=\s*["\']cover["\']{_TAG_ATTR_BODY}>',
    re.IGNORECASE | re.DOTALL
)
_RE_META_CONTENT = re.compile(r'(content\s*=\s*[\'"])(.*?)([\'"])', re.IGNORECASE)
# 用于重命名顺序统计的媒体标签（兼容 svg:image / xhtml:img 等 XML 命名空间前缀）
_RE_MEDIA_TAG = re.compile(rf'<(?:[a-zA-Z0-9_-]+:)?(?:img|image|source)(?=[\s/>]){_TAG_ATTR_BODY}>', re.IGNORECASE | re.DOTALL)
# 用于引用重写的所有可能指向图片资源的标签（含 <a href="..."> 图片超链接、<video poster="...">、<object data="...">、<link href="..."> 及命名空间前缀）
_RE_REF_TAG = re.compile(rf'<(?:[a-zA-Z0-9_-]+:)?(?:img|image|feimage|source|a|video|object|link|embed|input)(?=[\s/>]){_TAG_ATTR_BODY}>', re.IGNORECASE | re.DOTALL)
_RE_ATTR_IMG_REF = re.compile(
    r'((?<=[\s"\'])(?:src|(?:[a-zA-Z0-9_-]+:)?href|poster|data)\s*=\s*)([\'"])(.*?)(\2)',
    re.IGNORECASE | re.DOTALL
)
_RE_ATTR_SRCSET = re.compile(
    r'((?<=[\s"\'])srcset\s*=\s*)(?:([\'"])(.*?)(\2)|([^\s>]+))',
    re.IGNORECASE | re.DOTALL
)
_RE_CSS_URL = re.compile(r'(\burl\s*\(\s*)(?:([\'"])(.*?)(\2\s*\))|()([^)\'"]*?)(\s*\)))', re.IGNORECASE | re.DOTALL)
_RE_TAG_BLOCK = re.compile(rf'<[a-zA-Z0-9:]+\b{_TAG_ATTR_BODY}>', re.IGNORECASE | re.DOTALL)
_RE_HTML_COMMENT = re.compile(r'<!--.*?-->', re.DOTALL)
_RE_XML_ENC_BYTES = re.compile(rb'^\s*<\?xml[^>]*encoding=["\']([^"\']+)["\']', re.IGNORECASE)
_RE_XML_ENC_STR = re.compile(r'(^\s*<\?xml[^>]*?\bencoding=["\'])([^"\']+)(["\'])', re.IGNORECASE)

IMAGE_EXTENSIONS = frozenset(('.png', '.jpg', '.jpeg', '.webp', '.gif', '.bmp', '.svg', '.tif', '.tiff', '.ico'))

# 属于图像结构/显示控制而非隐私元数据的 Pillow info 键集合
_STRUCTURAL_INFO_KEYS = frozenset((
    'transparency', 'duration', 'loop', 'background', 'version', 'extension',
    'jfif', 'jfif_version', 'jfif_unit', 'jfif_density', 'dpi', 'aspect',
    'progressive', 'progression', 'interlace', 'compression', 'bitdepth', 'planes',
))

# 16 位 / 浮点灰度模式集合
_HIGH_BIT_GRAY_MODES = frozenset(('I', 'I;16', 'I;16B', 'I;16L', 'I;16N'))

_MIME_MAP = {
    'jpg': 'image/jpeg',
    'jpeg': 'image/jpeg',
    'png': 'image/png',
    'webp': 'image/webp',
    'gif': 'image/gif',
    'svg': 'image/svg+xml',
    'bmp': 'image/bmp',
    'tif': 'image/tiff',
    'tiff': 'image/tiff',
    'ico': 'image/x-icon',
}


class _DummyUnidentifiedImageError(Exception):
    pass


try:
    import PIL
    from PIL import Image, ImageTk, UnidentifiedImageError, ImageOps, ImageChops
    Image.MAX_IMAGE_PIXELS = MAX_PIXELS
except ImportError:
    PIL = None
    Image = None
    ImageTk = None
    UnidentifiedImageError = _DummyUnidentifiedImageError
    ImageOps = None
    ImageChops = None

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

HAS_IMAGEQUANT = False
imagequant = None
try:
    import imagequant as _iq
    if hasattr(_iq, 'quantize_pil_image'):
        imagequant = _iq
        HAS_IMAGEQUANT = True
except Exception:
    pass


def get_image_mime(filename_or_ext):
    """根据文件扩展名推断 EPUB / W3C 标准 MIME 类型"""
    ext = posixpath.splitext(filename_or_ext)[1].lower().lstrip('.')
    return _MIME_MAP.get(ext, 'image/jpeg')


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


def parse_srcset_candidates(srcset_val):
    """按 HTML5 srcset 语法解析候选项列表，返回 [(url, descriptor), ...]（兼容逗号后无空格）"""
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
                if ',' in clean_url and not clean_url.lower().startswith('data:'):
                    for part in clean_url.split(','):
                        part = part.strip()
                        if part:
                            candidates.append((part, ""))
                else:
                    candidates.append((clean_url, ""))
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
        elif ',' in url_token and not url_token.lower().startswith('data:'):
            for part in url_token.split(','):
                part = part.strip()
                if part:
                    candidates.append((part, ""))
        else:
            candidates.append((url_token, ""))

    return candidates


def canonical_epub_path(href):
    """统一 EPUB 容器路径归一化，清理首部斜杠与冗余相对段（保留合法上级相对段及文件名中的 #/? 字符）"""
    if not href:
        return ""
    unescaped = html.unescape(href)
    unquoted = unquote(unescaped).replace('\\', '/').strip()
    norm = posixpath.normpath(unquoted).lstrip('/')
    return "" if norm == '.' else norm


def normalize_epub_path(base_file_href, rel_url):
    """根据基准文件路径解析相对或根绝对路径，返回 (规范化路径, query/hash后缀)"""
    if not rel_url:
        return "", ""

    unescaped_url = html.unescape(rel_url)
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
        base_dir = posixpath.dirname(canonical_epub_path(base_file_href))
        norm_path = posixpath.normpath(posixpath.join(base_dir, unquoted)).lstrip('/')
    else:
        norm_path = posixpath.normpath(unquoted).lstrip('/')

    if norm_path == '.':
        norm_path = ""

    return norm_path, extra_suffix


def get_relative_epub_path(from_file_href, target_book_path):
    """计算从 from_file_href 到 target_book_path 的 POSIX 相对路径"""
    from_dir = posixpath.dirname(canonical_epub_path(from_file_href))
    target_norm = canonical_epub_path(target_book_path)
    try:
        rel = posixpath.relpath(target_norm, from_dir)
    except Exception:
        rel = target_norm
    return rel.replace('\\', '/')


def safe_decode_text(data):
    """安全解析 XML/SVG/HTML 文本编码，返回 (decoded_text, is_bytes)"""
    if isinstance(data, str):
        return data, False
    if not isinstance(data, bytes):
        return str(data), False

    match = _RE_XML_ENC_BYTES.search(data)
    if match:
        enc = match.group(1).decode('ascii', errors='ignore')
        try:
            return data.decode(enc), True
        except (UnicodeDecodeError, LookupError):
            pass

    try:
        return data.decode('utf-8'), True
    except UnicodeDecodeError:
        return data.decode('utf-8', errors='replace'), True


def update_xml_encoding_header(text, new_enc="utf-8"):
    """更新 XML 头部的 encoding 声明为 new_enc"""
    return _RE_XML_ENC_STR.sub(rf'\g<1>{new_enc}\g<3>', text, count=1)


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


def convert_cmyk_to_rgb(img):
    """转换 CMYK 印刷色彩空间为 RGB"""
    if img is None or img.mode != 'CMYK':
        return img

    srgb_profile = _get_srgb_profile()
    if ImageCms is not None and srgb_profile is not None:
        icc = img.info.get('icc_profile')
        if icc:
            try:
                in_profile = ImageCms.ImageCmsProfile(BytesIO(icc))
                return ImageCms.profileToProfile(img, in_profile, srgb_profile, outputMode='RGB')
            except Exception:
                pass

    try:
        return img.convert('RGB')
    except Exception:
        return img


def convert_icc_to_srgb(img):
    """在清除 ICC Profile 前将广色域 RGB/RGBA 图像转换至 sRGB，避免去元数据后偏色"""
    if img is None or ImageCms is None:
        return img
    if img.mode not in ('RGB', 'RGBA'):
        return img
    icc = img.info.get('icc_profile')
    if not icc:
        return img
    srgb_profile = _get_srgb_profile()
    if srgb_profile is None:
        return img
    try:
        in_profile = ImageCms.ImageCmsProfile(BytesIO(icc))
        return ImageCms.profileToProfile(img, in_profile, srgb_profile, outputMode=img.mode)
    except Exception:
        return img


def should_reencode_image(img_info, opts, img_obj):
    """在不触发完整像素解码的前提下判定图片是否需要重新编码"""
    orig_fmt = (img_obj.format or img_info['format']).upper()
    if orig_fmt == 'JPG':
        orig_fmt = 'JPEG'

    target_fmt = (opts['conv_target'] if opts.get('do_conv') else orig_fmt).upper()
    if target_fmt == 'JPG':
        target_fmt = 'JPEG'

    exif_obj = None
    exif_rot_needed = False
    if hasattr(img_obj, 'getexif'):
        try:
            exif_obj = img_obj.getexif()
            if exif_obj and exif_obj.get(0x0112, 1) not in (1, 0, None):
                exif_rot_needed = True
        except Exception:
            pass

    if img_obj.mode == 'CMYK':
        return True, target_fmt

    rot = img_info.get('rotate', 0)
    if rot != 0 or exif_rot_needed:
        return True, target_fmt

    if opts.get('do_conv') and target_fmt != orig_fmt:
        return True, target_fmt

    if opts.get('do_scale'):
        stype = opts.get('scale_type')
        cur_w, cur_h = img_obj.size
        if rot % 360 in (90, 270):
            cur_w, cur_h = cur_h, cur_w

        if stype == "percent" and opts.get('scale_percent') != 100:
            return True, target_fmt
        if stype == "width" and opts.get('scale_width') != cur_w:
            return True, target_fmt
        if stype == "height" and opts.get('scale_height') != cur_h:
            return True, target_fmt

    if opts.get('do_depth') and target_fmt == 'PNG' and img_obj.mode not in ('P', '1'):
        return True, target_fmt

    is_lossless_mode = opts.get('do_lossless') or (opts.get('do_conv') and opts.get('conv_type') == 'lossless')
    if target_fmt == 'JPEG' and is_lossless_mode and orig_fmt == 'JPEG':
        if not opts.get('strip_meta'):
            return False, target_fmt
        has_meta = (
            bool(exif_obj)
            or bool(getattr(img_obj, 'text', None))
            or any(k not in _STRUCTURAL_INFO_KEYS for k in img_obj.info)
        )
        return has_meta, target_fmt

    if (opts.get('do_qlty') or (opts.get('do_conv') and opts.get('conv_type') == 'quality')) and target_fmt in ('JPEG', 'WEBP'):
        return True, target_fmt

    if is_lossless_mode:
        return True, target_fmt

    if opts.get('do_qlty') and opts.get('auto_grayscale') and img_obj.mode not in ('L', 'LA', '1'):
        return True, target_fmt

    if opts.get('strip_meta'):
        if exif_obj:
            return True, target_fmt
        if getattr(img_obj, 'text', None):
            return True, target_fmt
        if any(k not in _STRUCTURAL_INFO_KEYS for k in img_obj.info):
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
    """将 16 位灰度图 (I;16 / I) 按线性比例正确缩放到 8 位灰度 L，避免 Pillow 直接 convert 截断为纯白"""
    if img.mode in _HIGH_BIT_GRAY_MODES:
        return img.point(lambda x: x * (1.0 / 256.0)).convert('L')
    return img.convert('L')


def is_near_grayscale(img, tolerance=8):
    """快速检测图像是否为黑白或近灰度图像（任意像素色差超过容差即视为彩色）"""
    if ImageChops is None or img is None or img.mode in ('L', 'LA', '1', 'F') or img.mode in _HIGH_BIT_GRAY_MODES:
        return False
    rgb = img.convert('RGB') if img.mode != 'RGB' else img
    r, g, b = rgb.split()
    if ImageChops.difference(r, g).getextrema()[1] > tolerance:
        return False
    return ImageChops.difference(r, b).getextrema()[1] <= tolerance


def encode_single_image(img_info, opts, raw_data):
    """
    统一的单图处理编码管线（供批处理与即时对比预览共用）。
    返回: (new_data_or_None, target_fmt, status)
    status 取值: 'encoded' | 'skipped_animated' | 'skipped_no_change' | 'kept_original'
    """
    with Image.open(BytesIO(raw_data)) as img:
        if getattr(img, 'is_animated', False) and getattr(img, 'n_frames', 1) > 1:
            return None, img_info['format'], 'skipped_animated'

        needs_reencode, target_fmt = should_reencode_image(img_info, opts, img)
        if not needs_reencode:
            return None, target_fmt, 'skipped_no_change'

        only_for_grayscale = False
        if opts.get('do_qlty') and opts.get('auto_grayscale'):
            opts_no_gray = dict(opts, auto_grayscale=False)
            only_for_grayscale = not should_reencode_image(img_info, opts_no_gray, img)[0]

        # 在触发完整像素解码（exif_transpose / 色彩转换 / 旋转）之前先校验原始尺寸上限
        orig_w, orig_h = img.size
        if orig_w * orig_h > MAX_PIXELS:
            raise ValueError(f"原始图片尺寸超出安全上限 ({orig_w}×{orig_h} > {MAX_PIXELS} 像素)")

        orig_fmt = (img.format or img_info['format']).upper()
        if orig_fmt == 'JPG':
            orig_fmt = 'JPEG'
        was_cmyk = (img.mode == 'CMYK')
        was_gray_mode = (img.mode in ('L', 'LA', '1') or img.mode in _HIGH_BIT_GRAY_MODES)
        orig_icc = None if was_cmyk else img.info.get('icc_profile')

        img = ImageOps.exif_transpose(img)
        preserved_exif = None
        if not opts.get('strip_meta') and hasattr(img, 'getexif'):
            try:
                exif_after_transpose = img.getexif()
                if exif_after_transpose:
                    preserved_exif = exif_after_transpose.tobytes()
            except Exception:
                pass

        img = convert_cmyk_to_rgb(img)

        rot_angle = img_info.get('rotate', 0)
        if rot_angle != 0:
            img = img.rotate(-rot_angle, expand=True)

        cur_w, cur_h = img.size

        if opts.get('do_scale'):
            stype = opts.get('scale_type')
            new_w, new_h = cur_w, cur_h

            if stype == "percent":
                factor = opts.get('scale_percent') / 100.0
                new_w = max(1, int(cur_w * factor))
                new_h = max(1, int(cur_h * factor))
            elif stype == "width" and cur_w > 0:
                val = opts.get('scale_width')
                new_w = val
                new_h = max(1, int(cur_h * (val / cur_w)))
            elif stype == "height" and cur_h > 0:
                val = opts.get('scale_height')
                new_h = val
                new_w = max(1, int(cur_w * (val / cur_h)))

            if new_w * new_h > MAX_PIXELS:
                raise ValueError(f"缩放后尺寸超出安全上限 ({new_w}×{new_h} > {MAX_PIXELS} 像素)")

            if (new_w, new_h) != (cur_w, cur_h):
                img = img.resize((new_w, new_h), get_resample_filter(cur_w, cur_h, new_w, new_h))

        save_kwargs = {'format': target_fmt}

        if opts.get('strip_meta'):
            # 清除 ICC Profile 前先将广色域 RGB/RGBA 转换到 sRGB，避免偏色
            img = convert_icc_to_srgb(img)
            # 保留 transparency 以免调色板 PNG / tRNS 透明通道丢失
            img.info = {k: img.info[k] for k in ('duration', 'loop', 'transparency') if k in img.info}
            if hasattr(img, 'getexif'):
                try:
                    exif = img.getexif()
                    if exif is not None:
                        exif.clear()
                except Exception:
                    pass
            if target_fmt in ('JPEG', 'WEBP', 'TIFF'):
                save_kwargs['exif'] = b""
            if target_fmt in ('JPEG', 'WEBP'):
                save_kwargs['icc_profile'] = None

        has_transparency = img.mode in ('RGBA', 'LA', 'PA') or ('transparency' in img.info)

        if target_fmt == 'JPEG':
            if has_transparency:
                bg = Image.new('RGB', img.size, (255, 255, 255))
                rgba_img = img.convert('RGBA')
                bg.paste(rgba_img, mask=rgba_img.split()[3])
                img = bg
            elif img.mode in _HIGH_BIT_GRAY_MODES:
                img = _downscale_high_bit_gray_to_l(img)
            elif img.mode not in ('RGB', 'L'):
                img = img.convert('RGB')
        elif target_fmt == 'PNG':
            # PNG 原生支持 16 位灰度 (I;16) 与 1 位二值图 (1)，避免转为 RGBA 丢失精度或暴涨体积
            if img.mode not in ('RGB', 'RGBA', 'P', 'L', 'LA', '1') and img.mode not in _HIGH_BIT_GRAY_MODES:
                img = img.convert('RGBA')
        elif target_fmt == 'BMP':
            # Pillow 的 BMP 编码器不支持 LA 模式
            if img.mode in _HIGH_BIT_GRAY_MODES:
                img = _downscale_high_bit_gray_to_l(img)
            elif img.mode == 'LA' or img.mode not in ('RGB', 'RGBA', 'P', 'L', '1'):
                img = img.convert('RGBA')
        else:
            if img.mode in _HIGH_BIT_GRAY_MODES:
                img = _downscale_high_bit_gray_to_l(img)
            elif img.mode not in ('RGB', 'RGBA', 'P', 'L', 'LA'):
                img = img.convert('RGBA')

        # 黑白/灰度图自动降色（质量压缩启用时生效，保留调色板/Alpha 透明通道）
        converted_to_gray = False
        if opts.get('do_qlty') and opts.get('auto_grayscale'):
            if is_near_grayscale(img):
                if target_fmt == 'JPEG':
                    img = img.convert('L')
                    converted_to_gray = True
                elif img.mode in ('RGBA', 'LA', 'PA') or ('transparency' in img.info):
                    rgba_tmp = img.convert('RGBA') if img.mode != 'RGBA' else img
                    alpha = rgba_tmp.getchannel('A')
                    if alpha.getextrema()[0] == 255:
                        img = rgba_tmp.convert('L')
                        img.info.pop('transparency', None)
                        converted_to_gray = True
                    elif target_fmt == 'BMP':
                        # BMP 不支持 LA 模式，含半透明通道时跳过灰度降色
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

        if opts.get('do_depth') and target_fmt == 'PNG' and img.mode not in ('P', '1'):
            if img.mode in _HIGH_BIT_GRAY_MODES:
                img = _downscale_high_bit_gray_to_l(img)

            def _fallback_quantize_png(pil_img):
                if pil_img.mode in ('RGBA', 'LA', 'PA') or ('transparency' in pil_img.info):
                    fastoctree = getattr(getattr(Image, 'Quantize', Image), 'FASTOCTREE', 2)
                    return pil_img.convert('RGBA').quantize(colors=256, method=fastoctree)
                return pil_img.convert('P', palette=Image.ADAPTIVE, colors=256)

            if HAS_IMAGEQUANT and imagequant is not None:
                try:
                    if img.mode != 'RGBA':
                        img = img.convert('RGBA')
                    img = imagequant.quantize_pil_image(img, max_quality=100)
                except Exception:
                    img = _fallback_quantize_png(img)
            else:
                img = _fallback_quantize_png(img)

        if opts.get('do_conv') and opts.get('conv_type') == 'quality':
            if target_fmt in ('JPEG', 'WEBP'):
                save_kwargs['quality'] = opts['conv_qlty']
        elif opts.get('do_qlty'):
            if target_fmt == 'JPEG':
                save_kwargs['quality'] = opts['jpg_qlty']
            elif target_fmt == 'WEBP':
                save_kwargs['quality'] = opts['webp_qlty']

        is_conv_lossless = opts.get('do_conv') and opts.get('conv_type') == 'lossless'
        if is_conv_lossless or opts.get('do_lossless'):
            lvl = opts['conv_lossless_level'] if is_conv_lossless else opts['lossless_level']
            if target_fmt == 'JPEG':
                save_kwargs['optimize'] = True
                save_kwargs['quality'] = 90 if orig_fmt == 'JPEG' else 95
            elif target_fmt == 'PNG':
                lvl_clamped = max(0, min(9, lvl))
                save_kwargs['compress_level'] = lvl_clamped
                if lvl_clamped >= 9:
                    save_kwargs['optimize'] = True
            elif target_fmt == 'WEBP':
                save_kwargs['lossless'] = True
                save_kwargs['method'] = max(0, min(6, lvl))

        # 未显式指定质量/无损参数时（如仅去元数据、仅旋转或仅缩放），避免强制 4:4:4 + Q95 导致普通 JPEG 体积暴涨
        if target_fmt == 'JPEG' and 'quality' not in save_kwargs:
            save_kwargs['quality'] = 90 if orig_fmt == 'JPEG' else 95
            save_kwargs['optimize'] = True
        elif target_fmt == 'WEBP' and 'quality' not in save_kwargs and not save_kwargs.get('lossless'):
            save_kwargs['quality'] = 95
        elif target_fmt == 'PNG' and 'optimize' not in save_kwargs and 'compress_level' not in save_kwargs:
            save_kwargs['optimize'] = True

        # 未勾选去元数据时，显式保留 EXIF（已校正方向）与 ICC Profile，防止 Pillow 默认丢弃导致广色域偏色
        # 若色彩空间发生灰度↔彩色/调色板切换（如彩色降灰度，或灰度图经 8 位量化转为 RGB 调色板），则不可回写旧 ICC
        is_gray_now = (img.mode in ('L', 'LA', '1') or img.mode in _HIGH_BIT_GRAY_MODES)
        icc_mode_compatible = (not converted_to_gray) and (was_gray_mode == is_gray_now)
        if not icc_mode_compatible:
            img.info.pop('icc_profile', None)
            if target_fmt in ('JPEG', 'WEBP'):
                save_kwargs['icc_profile'] = None
        if not opts.get('strip_meta'):
            if preserved_exif and target_fmt in ('JPEG', 'WEBP', 'PNG', 'TIFF'):
                save_kwargs['exif'] = preserved_exif
            if orig_icc and icc_mode_compatible and target_fmt in ('JPEG', 'WEBP', 'PNG', 'TIFF'):
                save_kwargs['icc_profile'] = orig_icc

        out_io = BytesIO()
        img.save(out_io, **save_kwargs)
        new_data = out_io.getvalue()

        # 防压缩体积膨胀保护（仅质量压缩开启时生效；若勾选去元数据则无需防护，强制输出清理后数据）
        if (
            opts.get('do_qlty')
            and opts.get('keep_smaller')
            and not opts.get('strip_meta')
            and not opts.get('do_conv')
            and not opts.get('do_scale')
            and rot_angle == 0
            and len(new_data) >= len(raw_data)
        ):
            return None, target_fmt, 'kept_original'

        return new_data, target_fmt, 'encoded'


def check_dependencies():
    """检查依赖库 Pillow 是否符合运行条件"""
    if PIL is None or Image is None:
        return "Pillow 库未安装或加载异常"

    ver_str = getattr(PIL, '__version__', '')
    match = re.search(r'^(\d+\.\d+(\.\d+)?)', str(ver_str))
    ver_tuple = tuple(map(int, match.group(1).split('.'))) if match else (0, 0, 0)
    if ver_tuple < (8, 0):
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
        self.fatal_error = False
        self.discard_changes = False
        self.has_modified = False
        self.temp_dir = None
        self.executor = None

        self._check_queue_job = None
        self._scroll_job = None
        self._resize_job = None

        self._existing_ids = set()
        self._existing_bookpaths = set()
        self._session_deleted_ids = set()
        self._session_deleted_bookpaths = set()
        self._cached_html_contents = None
        self._size_sort_order = None  # None | 'desc' | 'asc'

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

        self.root.title("CompressImg-Pro V1.1.6")
        self.root.geometry("1200x800")
        self.root.minsize(1140, 750)
        try:
            self.root.eval('tk::PlaceWindow . center')
        except Exception:
            pass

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
            fieldbackground=[('focus', t['accent']), ('readonly', t['input_bg']), ('disabled', t['input_bg']), ('!disabled', t['input_bg'])],
            selectbackground=[('focus', t['accent']), ('!focus', t['input_bg'])],
            selectforeground=[('focus', 'white'), ('!focus', t['fg'])],
            foreground=[('focus', 'white'), ('!focus', t['fg'])]
        )
        self.style.configure("TSpinbox", foreground=t['fg'], fieldbackground=t['input_bg'], background=t['btn_bg'])
        self.style.map(
            'TSpinbox',
            fieldbackground=[('focus', t['accent']), ('readonly', t['input_bg']), ('disabled', t['input_bg']), ('!disabled', t['input_bg'])],
            selectbackground=[('focus', t['accent']), ('!focus', t['input_bg'])],
            selectforeground=[('focus', 'white'), ('!focus', t['fg'])],
            foreground=[('focus', 'white'), ('!focus', t['fg'])]
        )

        self.style.configure("TFrame", background=t['bg'])
        self.style.configure("TLabelframe", background=t['bg'], borderwidth=1, bordercolor=t['border'])
        self.style.configure("TLabelframe.Label", font=(self.os_font, 11, "bold"), foreground=t['label_fg'], background=t['bg'])

        self.style.configure("TButton", font=(self.os_font, 10), padding=6, relief="flat", background=t['btn_bg'], foreground=t['fg'])
        self.style.map("TButton", background=[('active', t['btn_active']), ('disabled', t['btn_disabled_bg'])], foreground=[('disabled', t['btn_disabled_fg'])])

        self.style.configure("Accent.TButton", font=(self.os_font, 10, "bold"), padding=6, relief="flat", background=t['accent'], foreground="white")
        self.style.map(
            "Accent.TButton",
            background=[('active', t['accent_active']), ('disabled', t['btn_disabled_bg'])],
            foreground=[('disabled', t['btn_disabled_fg'])]
        )

        processing_color = "#154360"
        self.style.configure("Processing.TButton", font=(self.os_font, 10, "bold"), padding=6, relief="flat", background=processing_color, foreground="white")
        self.style.map("Processing.TButton", background=[('disabled', processing_color)], foreground=[('disabled', 'white')])

        error_color = "#e74c3c"
        self.style.configure("Error.TButton", font=(self.os_font, 10, "bold"), padding=6, relief="flat", background=error_color, foreground="white")
        self.style.map("Error.TButton", background=[('disabled', error_color)], foreground=[('disabled', 'white')])

        self.style.configure("Cancel.TButton", font=(self.os_font, 10), padding=6, relief="flat", background=t['cancel_bg'], foreground=t['cancel_fg'])
        self.style.map(
            "Cancel.TButton",
            background=[('active', t['cancel_active']), ('disabled', t['btn_disabled_bg'])],
            foreground=[('disabled', t['btn_disabled_fg'])]
        )

        self.style.configure("Treeview", rowheight=30, borderwidth=0, background=t['surface'], fieldbackground=t['surface'], foreground=t['fg'], font=(self.os_font, 10))
        self.style.configure("Treeview.Heading", font=(self.os_font, 10, "bold"), background=t['heading_bg'], foreground=t['fg'], relief="flat", padding=5)
        self.style.map('Treeview', background=[('selected', t['accent'])], foreground=[('selected', 'white')])
        self.style.map('Treeview.Heading', background=[('active', t['btn_active'])])

        self.init_data()
        self.build_ui()
        atexit.register(self._cleanup_temp_dir)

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
        try:
            atexit.unregister(self._cleanup_temp_dir)
        except Exception:
            pass

        for job_attr in ('_check_queue_job', '_scroll_job', '_resize_job'):
            job_id = getattr(self, job_attr, None)
            if job_id and self.root:
                try:
                    self.root.after_cancel(job_id)
                except Exception:
                    pass
                setattr(self, job_attr, None)

        if self.executor:
            try:
                self.executor.shutdown(wait=False, cancel_futures=True)
            except TypeError:
                self.executor.shutdown(wait=False)
            except Exception:
                pass
            self.executor = None

        if getattr(self, '_right_canvas', None) is not None:
            try:
                self._right_canvas.unbind_all("<MouseWheel>")
                self._right_canvas.unbind_all("<Button-4>")
                self._right_canvas.unbind_all("<Button-5>")
            except Exception:
                pass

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
        """优先通过 Sigil 官方 API 读取插件配置，不存在时回退读取插件目录本地文件"""
        if self.bk is not None and hasattr(self.bk, 'getPrefs'):
            try:
                bk_prefs = self.bk.getPrefs()
                if isinstance(bk_prefs, dict) and bk_prefs:
                    return bk_prefs
            except Exception as e:
                print(f"通过 Sigil API 读取配置失败，将回退本地文件: {e}")

        path = os.path.join(str(_PLUGIN_DIR), ".sigil_compress_plugin_prefs.json")
        if os.path.exists(path):
            try:
                with open(path, 'r', encoding='utf-8') as f:
                    data = json.load(f)
                    if isinstance(data, dict):
                        return data
            except Exception as e:
                print(f"读取配置文件失败: {e}")
        return {}

    def save_prefs(self):
        """将用户配置保存至插件目录"""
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
            'jpeg_qlty': _to_int(self.sp_jpeg_qlty.get(), 80),
            'webp_qlty': _to_int(self.sp_webp_qlty.get(), 80),
            'keep_smaller': self.var_keep_smaller.get(),
            'auto_grayscale': self.var_auto_grayscale.get(),
            'scale_type': self.var_scale_type.get(),
            'scale_percent': _to_int(self.sp_scale_percent.get(), 50),
            'scale_width': _to_int(self.sp_scale_width.get(), 800),
            'scale_height': _to_int(self.sp_scale_height.get(), 800),
            'depth_cmp': self.var_colordepth_cmp.get() if HAS_IMAGEQUANT else False,
            'lossless_lvl': f"{_to_int(self.combo_adv_lossless.get(), 2)}级",
            'strip_meta': self.var_strip_meta.get(),
            'batch_rename': self.var_batch_rename.get(),
            'filter_small': self.var_filter_small.get(),
            'protect_cover': self.var_protect_cover.get(),
            'panel_states': dict(getattr(self, 'panel_states', {}))
        }
        saved_via_bk = False
        if self.bk is not None and hasattr(self.bk, 'savePrefs'):
            try:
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

    def init_data(self):
        """遍历电子书位图资源，仅解析文件头获取分辨率，避免启动时全图解码"""
        if self.bk is None:
            return

        self.images.clear()
        cover_hrefs, cover_ids, _, _ = self._get_cover_hrefs_and_ids()
        try:
            for img_id, raw_href, mime in self.bk.image_iter():
                if mime == 'image/svg+xml' or raw_href.lower().endswith('.svg'):
                    continue
                try:
                    href = canonical_epub_path(raw_href)
                    data = self.bk.readfile(img_id)
                    size = len(data) if data else 0
                    filename = posixpath.basename(href)
                    ext = filename.rsplit('.', 1)[-1].upper() if '.' in filename else 'UNKNOWN'

                    w, h = 0, 0
                    if data:
                        try:
                            with Image.open(BytesIO(data)) as tmp_img:
                                w, h = tmp_img.size
                                exif = tmp_img.getexif()
                                if exif and exif.get(0x0112) in (5, 6, 7, 8):
                                    w, h = h, w
                        except Exception:
                            pass

                    bookpath = canonical_epub_path(self.bk.id_to_bookpath(img_id)) if hasattr(self.bk, 'id_to_bookpath') else href
                    self.images.append({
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
                        'is_cover': (img_id in cover_ids or href in cover_hrefs)
                    })
                except Exception as e:
                    print(f"读取图片 {img_id} 失败: {e}")
        except Exception as iter_err:
            print(f"遍历电子书图片失败: {iter_err}")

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
            self.run_process()
            return "break"

        def _on_escape(event):
            if event.widget is not None and event.widget.winfo_toplevel() != self.root:
                return None
            self.cancel_all_changes()
            return "break"

        self.root.bind('<Control-a>', _on_ctrl_a)
        self.root.bind('<Control-A>', _on_ctrl_a)
        self.root.bind('<Return>', _on_return)
        self.root.bind('<Escape>', _on_escape)

    def build_left_panel(self, parent):
        filter_frame = ttk.LabelFrame(parent, text=" 快速筛选 ")
        filter_frame.pack(fill=tk.X, side=tk.TOP, pady=5)

        inner_filter = ttk.Frame(filter_frame, padding=8)
        inner_filter.pack(fill=tk.X)

        self.var_jpg = tk.BooleanVar(value=True)
        self.var_png = tk.BooleanVar(value=True)
        self.var_webp = tk.BooleanVar(value=True)
        self.var_other = tk.BooleanVar(value=True)

        cb_jpg = ttk.Checkbutton(inner_filter, text="JPEG", variable=self.var_jpg, command=self.apply_filter)
        cb_jpg.pack(side=tk.LEFT, padx=5)
        cb_png = ttk.Checkbutton(inner_filter, text="PNG", variable=self.var_png, command=self.apply_filter)
        cb_png.pack(side=tk.LEFT, padx=5)
        cb_webp = ttk.Checkbutton(inner_filter, text="WEBP", variable=self.var_webp, command=self.apply_filter)
        cb_webp.pack(side=tk.LEFT, padx=5)
        cb_other = ttk.Checkbutton(inner_filter, text="其他", variable=self.var_other, command=self.apply_filter)
        cb_other.pack(side=tk.LEFT, padx=5)

        self.var_filter_small = tk.BooleanVar(value=self.prefs.get('filter_small', False))
        cb_filter_small = ttk.Checkbutton(inner_filter, text="过滤小图", variable=self.var_filter_small, command=self.apply_filter)
        cb_filter_small.pack(side=tk.LEFT, padx=(12, 5))

        self.var_protect_cover = tk.BooleanVar(value=self.prefs.get('protect_cover', False))
        cb_protect_cover = ttk.Checkbutton(inner_filter, text="保护封面", variable=self.var_protect_cover, command=self.apply_filter)
        cb_protect_cover.pack(side=tk.LEFT, padx=5)

        btn_rev = ttk.Button(inner_filter, text="反 选", command=self.select_reverse, width=6)
        btn_rev.pack(side=tk.RIGHT, padx=5)
        btn_all = ttk.Button(inner_filter, text="全 选", command=self.select_all, width=6)
        btn_all.pack(side=tk.RIGHT, padx=5)

        self._managed_widgets.extend([cb_jpg, cb_png, cb_webp, cb_other, cb_filter_small, cb_protect_cover, btn_rev, btn_all])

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

        self.tree = ttk.Treeview(tree_frame, columns=('Name', 'Format', 'Size', 'Rotate'), show='headings', selectmode="extended")
        self.tree.heading('Name', text='文件名称')
        self.tree.column('Name', minwidth=150, anchor='w')
        self.tree.heading('Format', text='格式')
        self.tree.column('Format', minwidth=60, anchor='center')
        self.tree.heading('Size', text='体积', command=self.toggle_size_sort)
        self.tree.column('Size', minwidth=70, anchor='e')
        self.tree.heading('Rotate', text='旋转状态')
        self.tree.column('Rotate', minwidth=60, anchor='center')

        def _on_tree_resize(event):
            w = event.width
            if getattr(self.tree, '_last_width', None) != w and w > 100:
                self.tree._last_width = w
                name_w = int(w * 0.50)
                rem = w - name_w
                col_w = rem // 3
                rot_w = rem - (col_w * 2)

                self.tree.column('Name', width=name_w)
                self.tree.column('Format', width=col_w)
                self.tree.column('Size', width=col_w)
                self.tree.column('Rotate', width=rot_w)

        self.tree.bind('<Configure>', _on_tree_resize)
        self.tree.tag_configure('even', background=self.theme['stripe_even'])
        self.tree.tag_configure('odd', background=self.theme['stripe_odd'])

        yscrollbar = ttk.Scrollbar(tree_frame, orient=tk.VERTICAL, command=self.tree.yview)
        self.tree.configure(yscroll=yscrollbar.set)

        self.tree.grid(row=0, column=0, sticky='nsew')
        yscrollbar.grid(row=0, column=1, sticky='ns')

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

        self.btn_run = ttk.Button(self.action_frame, text="🚀 执 行 处 理", command=self.run_process, style="Accent.TButton")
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

        canvas = tk.Canvas(scroll_container, bg=self.bg_color, highlightthickness=0, borderwidth=0, width=340)
        self._right_canvas = canvas

        options_frame = ttk.Frame(canvas)
        options_frame.columnconfigure(0, weight=1)
        canvas_window = canvas.create_window((0, 0), window=options_frame, anchor="nw")

        def _update_scroll_region():
            if canvas.winfo_exists():
                bbox = canvas.bbox("all")
                canvas.configure(scrollregion=bbox)
                if bbox and (bbox[3] - bbox[1]) <= canvas.winfo_height():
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
            _update_scroll_region()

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
            bbox = canvas.bbox("all")
            if not bbox:
                return
            if (bbox[3] - bbox[1]) <= canvas.winfo_height():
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

        def _bind_mousewheel(_event):
            canvas.bind_all("<MouseWheel>", _on_mousewheel)
            canvas.bind_all("<Button-4>", _on_mousewheel)
            canvas.bind_all("<Button-5>", _on_mousewheel)

        def _unbind_mousewheel(_event):
            canvas.unbind_all("<MouseWheel>")
            canvas.unbind_all("<Button-4>")
            canvas.unbind_all("<Button-5>")

        canvas.bind("<Enter>", _bind_mousewheel)
        canvas.bind("<Leave>", _unbind_mousewheel)
        canvas.pack(fill=tk.BOTH, expand=True)

        # 1. 格式转化（展开即启用，折叠即关闭）
        inner_conv = self._create_collapsible(options_frame, "格式转化", "panel_conv", mode_group='format')
        inner_conv.columnconfigure(0, weight=1)
        inner_conv.columnconfigure(1, weight=0)

        ttk.Label(inner_conv, text="目标图片格式:").grid(row=0, column=0, sticky=tk.W, pady=5)
        self.combo_conv = ttk.Combobox(inner_conv, values=["JPEG", "PNG", "WEBP"], state="readonly", width=10)
        self.combo_conv.set(self.prefs.get('combo_conv', 'JPEG'))
        self.combo_conv.grid(row=0, column=1, sticky=tk.E, pady=5, padx=(5, 0))
        self.combo_conv.bind('<<ComboboxSelected>>', lambda e: self.update_states())

        self.var_conv_type = tk.StringVar(value=self.prefs.get('conv_type', 'quality'))
        self.rb_conv_lossless = ttk.Radiobutton(inner_conv, text="无损转换", variable=self.var_conv_type, value="lossless", command=self.update_states)
        self.rb_conv_lossless.grid(row=1, column=0, sticky=tk.W, pady=5)

        self.combo_conv_lossless_level = ttk.Combobox(inner_conv, values=[f"{i}级" for i in range(10)], state="readonly", width=10)
        self.combo_conv_lossless_level.set(self.prefs.get('conv_lossless_lvl', '2级'))
        self.combo_conv_lossless_level.grid(row=1, column=1, sticky=tk.E, pady=5, padx=(5, 0))

        self.rb_conv_qlty = ttk.Radiobutton(inner_conv, text="质量压缩", variable=self.var_conv_type, value="quality", command=self.update_states)
        self.rb_conv_qlty.grid(row=2, column=0, sticky=tk.W, pady=5)

        self.sp_conv_qlty = ttk.Spinbox(inner_conv, from_=5, to=100, width=10)
        self.sp_conv_qlty.set(self.prefs.get('conv_qlty', 80))
        self.sp_conv_qlty.grid(row=2, column=1, sticky=tk.E, pady=5, padx=(5, 0))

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

        # 3. 图片缩放（独立功能组：展开即启用，可与格式转化/质量压缩/高级无损压缩同时展开）
        inner_scale = self._create_collapsible(options_frame, "图片缩放", "panel_scale", mode_group=None)
        inner_scale.columnconfigure(0, weight=1)
        inner_scale.columnconfigure(1, weight=0)

        self.var_scale_type = tk.StringVar(value=self.prefs.get('scale_type', 'percent'))

        self.rb_scale_percent = ttk.Radiobutton(inner_scale, text="按百分比缩放", variable=self.var_scale_type, value="percent", command=self.update_states)
        self.rb_scale_percent.grid(row=0, column=0, sticky=tk.W, pady=5)

        self.sp_scale_percent = ttk.Spinbox(inner_scale, from_=1, to=500, width=10)
        self.sp_scale_percent.set(self.prefs.get('scale_percent', 50))
        self.sp_scale_percent.grid(row=0, column=1, sticky=tk.E, pady=5, padx=(5, 0))

        self.rb_scale_width = ttk.Radiobutton(inner_scale, text="按指定宽度缩放", variable=self.var_scale_type, value="width", command=self.update_states)
        self.rb_scale_width.grid(row=1, column=0, sticky=tk.W, pady=5)

        self.sp_scale_width = ttk.Spinbox(inner_scale, from_=1, to=10000, width=10)
        self.sp_scale_width.set(self.prefs.get('scale_width', 800))
        self.sp_scale_width.grid(row=1, column=1, sticky=tk.E, pady=5, padx=(5, 0))

        self.rb_scale_height = ttk.Radiobutton(inner_scale, text="按指定高度缩放", variable=self.var_scale_type, value="height", command=self.update_states)
        self.rb_scale_height.grid(row=2, column=0, sticky=tk.W, pady=5)

        self.sp_scale_height = ttk.Spinbox(inner_scale, from_=1, to=10000, width=10)
        self.sp_scale_height.set(self.prefs.get('scale_height', 800))
        self.sp_scale_height.grid(row=2, column=1, sticky=tk.E, pady=5, padx=(5, 0))

        # 4. 高级压缩（展开即启用无损压缩，可选附加 PNG 8位位深压缩）
        inner_adv = self._create_collapsible(options_frame, "高级无损压缩", "panel_adv", mode_group='advanced')
        inner_adv.columnconfigure(0, weight=1)
        inner_adv.columnconfigure(1, weight=0)

        ttk.Label(inner_adv, text="无损压缩级别:").grid(row=0, column=0, sticky=tk.W, pady=5)
        self.combo_adv_lossless = ttk.Combobox(inner_adv, values=[f"{i}级" for i in range(10)], state="readonly", width=10)
        self.combo_adv_lossless.set(self.prefs.get('lossless_lvl', '2级'))
        self.combo_adv_lossless.grid(row=0, column=1, sticky=tk.E, padx=(5, 0))

        initial_depth_val = self.prefs.get('depth_cmp', False) if HAS_IMAGEQUANT else False
        self.var_colordepth_cmp = tk.BooleanVar(value=initial_depth_val)

        self.chk_depth_cmp = ttk.Checkbutton(
            inner_adv,
            text="附加位深压缩 (PNG转8位)",
            variable=self.var_colordepth_cmp,
            command=self.update_states
        )
        self.chk_depth_cmp.grid(row=1, column=0, columnspan=2, sticky=tk.W, pady=(8, 2))

        if not HAS_IMAGEQUANT:
            strike_font = tkfont.Font(family=self.os_font, size=10, overstrike=1)
            self.style.configure("Strikethrough.TCheckbutton", font=strike_font)
            self.style.map(
                "Strikethrough.TCheckbutton",
                font=[('disabled', strike_font), ('!disabled', strike_font)],
                foreground=[('disabled', self.theme['strike_fg']), ('!disabled', self.theme['strike_fg'])]
            )
            self.chk_depth_cmp.config(style="Strikethrough.TCheckbutton", state=tk.DISABLED)
            self.var_colordepth_cmp.set(False)

        # 5. 隐私与清理（独立功能组：折叠即整体关闭，展开按勾选生效）
        inner_meta = self._create_collapsible(options_frame, "隐私与清理", "panel_meta", mode_group=None)
        inner_meta.columnconfigure(0, weight=1)

        self.var_strip_meta = tk.BooleanVar(value=self.prefs.get('strip_meta', False))
        chk_strip_meta = ttk.Checkbutton(inner_meta, text="清除图片元数据 (EXIF等)", variable=self.var_strip_meta, command=self.check_run_state)
        chk_strip_meta.grid(row=0, column=0, sticky=tk.W)

        self.var_batch_rename = tk.BooleanVar(value=self.prefs.get('batch_rename', False))
        chk_batch_rename = ttk.Checkbutton(inner_meta, text="按HTML调用顺序批量重命名", variable=self.var_batch_rename, command=self.check_run_state)
        chk_batch_rename.grid(row=1, column=0, sticky=tk.W, pady=(6, 0))

        self._managed_widgets.extend([
            self.combo_conv, self.rb_conv_lossless, self.combo_conv_lossless_level,
            self.rb_conv_qlty, self.sp_conv_qlty, self.sp_jpeg_qlty, self.sp_webp_qlty,
            chk_keep_smaller, chk_auto_grayscale,
            self.rb_scale_percent, self.sp_scale_percent, self.rb_scale_width, self.sp_scale_width,
            self.rb_scale_height, self.sp_scale_height, self.chk_depth_cmp, self.combo_adv_lossless,
            chk_strip_meta, chk_batch_rename
        ])

    def _set_ui_enabled(self, enabled=True):
        self._ui_disabled = not enabled
        tk_state = tk.NORMAL if enabled else tk.DISABLED

        for widget in self._managed_widgets:
            try:
                if widget == self.chk_depth_cmp and not HAS_IMAGEQUANT:
                    widget.config(state=tk.DISABLED)
                    continue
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
            if target == "JPEG":
                self.var_conv_type.set("quality")
                self.rb_conv_lossless.state(['disabled'])
                self.rb_conv_qlty.state(['!disabled'])
                self.combo_conv_lossless_level.config(state="disabled")
                self.sp_conv_qlty.config(state="normal")
            elif target == "PNG":
                self.var_conv_type.set("lossless")
                self.rb_conv_lossless.state(['!disabled'])
                self.rb_conv_qlty.state(['disabled'])
                self.combo_conv_lossless_level.config(state="readonly")
                self.sp_conv_qlty.config(state="disabled")
            else:  # WEBP
                self.rb_conv_lossless.state(['!disabled'])
                self.rb_conv_qlty.state(['!disabled'])
                if self.var_conv_type.get() == "lossless":
                    self.combo_conv_lossless_level.config(state="readonly")
                    self.sp_conv_qlty.config(state="disabled")
                else:
                    self.combo_conv_lossless_level.config(state="disabled")
                    self.sp_conv_qlty.config(state="normal")
        else:
            self.rb_conv_lossless.state(['disabled'])
            self.rb_conv_qlty.state(['disabled'])
            self.combo_conv_lossless_level.config(state="disabled")
            self.sp_conv_qlty.config(state="disabled")

        if self._is_panel_open('panel_scale'):
            stype = self.var_scale_type.get()
            self.sp_scale_percent.config(state="normal" if stype == "percent" else "disabled")
            self.sp_scale_width.config(state="normal" if stype == "width" else "disabled")
            self.sp_scale_height.config(state="normal" if stype == "height" else "disabled")
        else:
            self.sp_scale_percent.config(state="disabled")
            self.sp_scale_width.config(state="disabled")
            self.sp_scale_height.config(state="disabled")

        if not HAS_IMAGEQUANT:
            self.var_colordepth_cmp.set(False)
            self.chk_depth_cmp.config(state=tk.DISABLED)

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

    def toggle_size_sort(self):
        """点击体积表头切换排序：降序 -> 升序 -> 原始顺序"""
        if self._ui_disabled:
            return
        if self._size_sort_order is None:
            self._size_sort_order = 'desc'
            self.tree.heading('Size', text='体积 ▼')
        elif self._size_sort_order == 'desc':
            self._size_sort_order = 'asc'
            self.tree.heading('Size', text='体积 ▲')
        else:
            self._size_sort_order = None
            self.tree.heading('Size', text='体积')
        self.refresh_tree()

    def refresh_tree(self):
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
        protect_cover = self.var_protect_cover.get()
        visible_items = []
        for idx, img in enumerate(self.images):
            if protect_cover and img.get('is_cover'):
                img['selected'] = False
                continue
            if filter_small and img['size'] < SMALL_FILE_THRESHOLD_BYTES:
                img['selected'] = False
                continue
            if img['format'] in known_exts:
                if img['format'] not in allowed_exts:
                    img['selected'] = False
                    continue
            elif not allow_other:
                img['selected'] = False
                continue
            visible_items.append((idx, img))

        if self._size_sort_order == 'desc':
            visible_items.sort(key=lambda pair: pair[1]['size'], reverse=True)
        elif self._size_sort_order == 'asc':
            visible_items.sort(key=lambda pair: pair[1]['size'])

        to_select = []
        for display_idx, (idx, img) in enumerate(visible_items):
            size_str = f"{img['size'] / 1024:.1f} KB"
            rot = img['rotate'] % 360
            if rot == 0:
                rot_str = ""
            elif rot == 90:
                rot_str = "↻ 90°"
            elif rot == 180:
                rot_str = "180°"
            elif rot == 270:
                rot_str = "↺ 90°"
            else:
                rot_str = f"↻ {rot}°"

            stripe_tag = 'even' if display_idx % 2 == 0 else 'odd'
            item = self.tree.insert('', tk.END, values=(img['filename'], img['format'], size_str, rot_str), tags=(str(idx), stripe_tag))
            if img['selected']:
                to_select.append(item)

        if to_select:
            self.tree.selection_set(to_select)

        self._is_refreshing = False
        self.check_run_state()

    def on_tree_select(self, event):
        if getattr(self, '_is_refreshing', False) or self._ui_disabled:
            return

        selected_items = set(self.tree.selection())
        for item in self.tree.get_children():
            idx = int(self.tree.item(item, 'tags')[0])
            self.images[idx]['selected'] = (item in selected_items)

        self.check_run_state()

    def select_all(self):
        if self._ui_disabled:
            return
        self.tree.selection_set(self.tree.get_children())
        self.on_tree_select(None)

    def select_reverse(self):
        if self._ui_disabled:
            return
        selected = set(self.tree.selection())
        new_selection = [item for item in self.tree.get_children() if item not in selected]
        self.tree.selection_set(new_selection)
        self.on_tree_select(None)

    def apply_filter(self):
        if self._ui_disabled:
            return
        self.refresh_tree()

    def rotate_selected(self, angle):
        if self._ui_disabled:
            return
        for item in self.tree.selection():
            idx = int(self.tree.item(item, 'tags')[0])
            self.images[idx]['rotate'] = 0 if angle == 0 else (self.images[idx]['rotate'] + angle) % 360
        self.refresh_tree()

    def on_tree_double_click(self, event):
        if self._ui_disabled:
            return
        item = self.tree.identify_row(event.y)
        if not item:
            return
        tags = self.tree.item(item, 'tags')
        if tags:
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

        conv_qlty = sanitize_sp(self.sp_conv_qlty, 5, 100, 80)
        jpg_qlty = sanitize_sp(self.sp_jpeg_qlty, 5, 95, 80)
        webp_qlty = sanitize_sp(self.sp_webp_qlty, 5, 100, 80)
        scale_percent = sanitize_sp(self.sp_scale_percent, 1, 500, 50)
        scale_width = sanitize_sp(self.sp_scale_width, 1, 10000, 800)
        scale_height = sanitize_sp(self.sp_scale_height, 1, 10000, 800)

        try:
            adv_lossless_lvl = int(self.combo_adv_lossless.get().replace("级", ""))
        except ValueError:
            adv_lossless_lvl = 2

        try:
            conv_lossless_lvl = int(self.combo_conv_lossless_level.get().replace("级", ""))
        except ValueError:
            conv_lossless_lvl = 2

        do_conv = self._is_panel_open('panel_conv')
        do_adv = self._is_panel_open('panel_adv')
        meta_open = self._is_panel_open('panel_meta')

        return {
            'do_conv': do_conv,
            'conv_target': self.combo_conv.get() if do_conv else None,
            'conv_type': self.var_conv_type.get(),
            'conv_qlty': conv_qlty,
            'conv_lossless_level': conv_lossless_lvl,

            'do_qlty': self._is_panel_open('panel_qlty'),
            'jpg_qlty': jpg_qlty,
            'webp_qlty': webp_qlty,
            'keep_smaller': self.var_keep_smaller.get(),
            'auto_grayscale': self.var_auto_grayscale.get(),

            'do_scale': self._is_panel_open('panel_scale'),
            'scale_type': self.var_scale_type.get(),
            'scale_percent': scale_percent,
            'scale_width': scale_width,
            'scale_height': scale_height,

            'do_depth': (do_adv and self.var_colordepth_cmp.get()) if HAS_IMAGEQUANT else False,
            'do_lossless': do_adv,
            'lossless_level': adv_lossless_lvl,

            'strip_meta': meta_open and self.var_strip_meta.get(),
            'batch_rename': meta_open and self.var_batch_rename.get()
        }

    def preview_image(self, img_info):
        if self.bk is None:
            return

        try:
            raw_data = self.bk.readfile(img_info['id'])
            if not raw_data:
                return

            with Image.open(BytesIO(raw_data)) as orig_img:
                pw_raw, ph_raw = orig_img.size
                if pw_raw * ph_raw > MAX_PIXELS:
                    raise ValueError(f"图片尺寸超出预览安全上限 ({pw_raw}×{ph_raw} > {MAX_PIXELS} 像素)")
                base_img = ImageOps.exif_transpose(orig_img)
                base_img = convert_cmyk_to_rgb(base_img)
                if base_img.mode in _HIGH_BIT_GRAY_MODES:
                    base_img = _downscale_high_bit_gray_to_l(base_img)
                elif base_img.mode == 'F':
                    base_img = base_img.convert('L')
                base_img.load()

            if img_info.get('rotate', 0):
                base_img = base_img.rotate(-img_info['rotate'], expand=True)

            orig_w, orig_h = base_img.size
            orig_bytes = len(raw_data)

            win = tk.Toplevel(self.root)
            win.title(f"图片预览 - {img_info['filename']}")
            win.configure(background=self.theme['bg'])
            win.transient(self.root)
            win.grab_set()

            def _fit_photo(pil_img, max_w, max_h):
                w, h = pil_img.size
                scale = min(1.0, max_w / float(w) if w > 0 else 1.0, max_h / float(h) if h > 0 else 1.0)
                pw, ph = max(1, int(w * scale)), max(1, int(h * scale))
                disp = pil_img.resize((pw, ph), get_resample_filter(w, h, pw, ph)) if (pw, ph) != (w, h) else pil_img
                return ImageTk.PhotoImage(disp)

            main_f = ttk.Frame(win, padding=15)
            main_f.pack(fill=tk.BOTH, expand=True)

            img_container = ttk.Frame(main_f)
            img_container.pack(fill=tk.BOTH, expand=True, pady=(0, 10))

            img_block = ttk.Frame(img_container)
            img_block.pack(anchor=tk.CENTER, expand=True)

            left_box = ttk.Frame(img_block)
            left_box.pack(side=tk.LEFT, padx=8, anchor=tk.N)
            lbl_left_title = ttk.Label(left_box, text="原图", font=(self.os_font, 9, "bold"))
            lbl_left_title.pack(pady=(0, 4))
            photo_orig = _fit_photo(base_img, 760, 540)
            img_lbl_orig = ttk.Label(left_box, image=photo_orig)
            img_lbl_orig.image = photo_orig
            img_lbl_orig.pack()

            right_box = ttk.Frame(img_block)
            lbl_right_title = ttk.Label(right_box, text="压缩后预览", font=(self.os_font, 9, "bold"), foreground=self.theme['panel_active'])
            lbl_right_title.pack(pady=(0, 4))
            img_lbl_cmp = ttk.Label(right_box)
            img_lbl_cmp.pack()

            info_str = f"文件名: {img_info['filename']}   |   分辨率: {orig_w} × {orig_h} px   |   体积: {format_bytes(orig_bytes)}   |   格式: {img_info['format']}"
            lbl_info = ttk.Label(main_f, text=info_str, font=(self.os_font, 9), foreground=self.theme['fg_muted'])
            lbl_info.pack(pady=(0, 6))

            lbl_cmp_stat = ttk.Label(main_f, text="", font=(self.os_font, 9, "bold"), foreground=self.theme['panel_active'])
            lbl_cmp_stat.pack(pady=(0, 10))

            def _center_win():
                win.update_idletasks()
                center_x = max(0, self.root.winfo_x() + (self.root.winfo_width() - win.winfo_width()) // 2)
                center_y = max(0, self.root.winfo_y() + (self.root.winfo_height() - win.winfo_height()) // 2)
                win.geometry(f"+{center_x}+{center_y}")

            compare_state = {'busy': False, 'closed': False, 'poll_job': None}
            cmp_q = queue.Queue()

            def _close_preview(event=None):
                compare_state['closed'] = True
                if compare_state['poll_job'] is not None:
                    try:
                        win.after_cancel(compare_state['poll_job'])
                    except Exception:
                        pass
                    compare_state['poll_job'] = None
                try:
                    win.destroy()
                except Exception:
                    pass

            def _poll_compare():
                compare_state['poll_job'] = None
                if compare_state['closed'] or not win.winfo_exists():
                    return
                try:
                    ok, payload = cmp_q.get_nowait()
                except queue.Empty:
                    compare_state['poll_job'] = win.after(40, _poll_compare)
                    return

                compare_state['busy'] = False
                btn_compare.config(state=tk.NORMAL, text="⚡ 按当前参数试压对比")

                if not ok:
                    lbl_cmp_stat.config(text="")
                    messagebox.showerror("试压预览失败", f"试压计算异常: {payload}", parent=win)
                    return

                cmp_img, new_bytes, target_fmt, status = payload
                if cmp_img is None:
                    right_box.pack_forget()
                    if status == 'kept_original':
                        lbl_cmp_stat.config(text="防体积膨胀保护已触发：压缩后未变小，将保留原图。")
                    elif status == 'skipped_animated':
                        lbl_cmp_stat.config(text="检测到动图，将自动跳过以保留动画帧。")
                    else:
                        lbl_cmp_stat.config(text="当前右侧参数未触发重编码（请先展开所需功能栏）。")
                    _center_win()
                    return

                cmp_w, cmp_h = cmp_img.size
                diff = orig_bytes - new_bytes
                pct = (diff / float(orig_bytes) * 100.0) if orig_bytes > 0 else 0.0

                p_left = _fit_photo(base_img, 480, 480)
                img_lbl_orig.config(image=p_left)
                img_lbl_orig.image = p_left

                p_right = _fit_photo(cmp_img, 480, 480)
                img_lbl_cmp.config(image=p_right)
                img_lbl_cmp.image = p_right

                lbl_left_title.config(text=f"原图 ({orig_w}×{orig_h} · {format_bytes(orig_bytes)})")
                lbl_right_title.config(text=f"压缩后 {target_fmt} ({cmp_w}×{cmp_h} · {format_bytes(new_bytes)})")
                if not right_box.winfo_ismapped():
                    right_box.pack(side=tk.LEFT, padx=8, anchor=tk.N)

                if diff >= 0:
                    lbl_cmp_stat.config(text=f"对比结果：{format_bytes(orig_bytes)} → {format_bytes(new_bytes)}   |   节省 {format_bytes(diff)} (-{pct:.1f}%)")
                else:
                    lbl_cmp_stat.config(text=f"对比结果：{format_bytes(orig_bytes)} → {format_bytes(new_bytes)}   |   增加 {format_bytes(-diff)} (+{-pct:.1f}%)")
                _center_win()

            def _run_compare():
                if compare_state['busy'] or compare_state['closed']:
                    return
                try:
                    opts = self._collect_current_opts()
                except Exception as opt_err:
                    messagebox.showerror("试压预览失败", f"读取参数异常: {opt_err}", parent=win)
                    return

                img_info_snap = dict(img_info)
                compare_state['busy'] = True
                btn_compare.config(state=tk.DISABLED, text="⏳ 试压计算中...")
                lbl_cmp_stat.config(text="正在按当前参数试压计算，请稍候...")

                def _worker():
                    try:
                        new_data, target_fmt, status = encode_single_image(img_info_snap, opts, raw_data)
                        if new_data is None:
                            cmp_q.put((True, (None, 0, target_fmt, status)))
                            return
                        with Image.open(BytesIO(new_data)) as cmp_raw:
                            cmp_img = convert_cmyk_to_rgb(cmp_raw.copy())
                            if cmp_img.mode in _HIGH_BIT_GRAY_MODES:
                                cmp_img = _downscale_high_bit_gray_to_l(cmp_img)
                            elif cmp_img.mode == 'F':
                                cmp_img = cmp_img.convert('L')
                            cmp_img.load()
                        cmp_q.put((True, (cmp_img, len(new_data), target_fmt, status)))
                    except Exception as cmp_err:
                        cmp_q.put((False, cmp_err))

                threading.Thread(target=_worker, daemon=True).start()
                compare_state['poll_job'] = win.after(40, _poll_compare)

            btn_bar = ttk.Frame(main_f)
            btn_bar.pack()
            btn_compare = ttk.Button(btn_bar, text="⚡ 按当前参数试压对比", command=_run_compare, style="Accent.TButton")
            btn_compare.pack(side=tk.LEFT, padx=(0, 10))
            ttk.Button(btn_bar, text="关 闭", command=_close_preview, width=10).pack(side=tk.LEFT)
            win.protocol("WM_DELETE_WINDOW", _close_preview)
            win.bind('<Escape>', _close_preview)

            _center_win()

        except Exception as e:
            messagebox.showerror("预览失败", f"无法加载并预览图片: {e}", parent=self.root)

    def _get_cover_hrefs_and_ids(self):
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
                matches = _RE_COVER_META_1.findall(meta_xml) + _RE_COVER_META_2.findall(meta_xml)
                for cid in matches:
                    cover_ids.add(cid)
                    try:
                        href = self.bk.id_to_href(cid)
                        if href:
                            cover_hrefs.add(canonical_epub_path(href))
                    except Exception:
                        pass
        except Exception:
            pass

        try:
            # 规范修复：使用 manifest_epub3_iter() 获取第 4 列 properties，而非 3 元组的 manifest_iter()
            if hasattr(self.bk, 'manifest_epub3_iter'):
                manifest_items = self.bk.manifest_epub3_iter()
            else:
                manifest_items = self.bk.manifest_iter()

            for item in manifest_items:
                item_id = item[0]
                item_href = canonical_epub_path(item[1])
                props = str(item[3]) if len(item) >= 4 and item[3] else ""

                if 'cover-image' in props:
                    cover_ids.add(item_id)
                    cover_hrefs.add(item_href)
                if 'cover' in props and item_href.lower().endswith(('.html', '.xhtml')):
                    cover_html_ids.add(item_id)
                    cover_html_hrefs.add(item_href)
                if item_id.lower() in ('cover', 'cover-image', 'cover_image'):
                    if posixpath.splitext(item_href.lower())[1] in IMAGE_EXTENSIONS:
                        cover_ids.add(item_id)
                        cover_hrefs.add(item_href)
        except Exception:
            pass

        return cover_hrefs, cover_ids, cover_html_hrefs, cover_html_ids

    def _get_html_and_svg_contents(self):
        """按 Spine 顺序读取 XHTML（text_iter 已内置 Spine 排序）与独立 SVG 内容并缓存"""
        if self.bk is None:
            return []

        text_files = []
        seen_ids = set()

        # 规范修复：text_iter() 直接按 Spine 顺序返回 (id, href)，避免误用 spine_iter() 的 (id, linear, href)
        if hasattr(self.bk, 'text_iter'):
            try:
                for html_id, raw_href in self.bk.text_iter():
                    text_files.append((html_id, canonical_epub_path(raw_href)))
                    seen_ids.add(html_id)
            except Exception:
                pass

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
                        text_files.append((item_id, canonical_epub_path(raw_href)))
                        seen_ids.add(item_id)
            except Exception:
                pass

        contents = []
        for file_id, file_href in text_files:
            try:
                data = self.bk.readfile(file_id)
                if data is None:
                    continue
                text, is_bytes = safe_decode_text(data)
                contents.append((file_id, file_href, text, is_bytes))
            except Exception as e:
                print(f"读取文本/SVG文件 {file_href} 内容失败: {e}")
        return contents

    def _compute_rename_stems(self, selected_imgs, cover_info, html_contents):
        cover_hrefs, cover_ids, cover_html_hrefs, cover_html_ids = cover_info

        rename_candidates = [
            img for img in selected_imgs
            if img['id'] not in cover_ids and canonical_epub_path(img['href']) not in cover_hrefs
        ]
        href_to_imgid = {canonical_epub_path(img['href']): img['id'] for img in rename_candidates}
        bookpath_to_imgid = {canonical_epub_path(img.get('bookpath', img['href'])): img['id'] for img in rename_candidates}
        href_to_imgid_lower = {}
        for k, v in href_to_imgid.items():
            kl = k.lower()
            href_to_imgid_lower[kl] = None if kl in href_to_imgid_lower else v
        bookpath_to_imgid_lower = {}
        for k, v in bookpath_to_imgid.items():
            kl = k.lower()
            bookpath_to_imgid_lower[kl] = None if kl in bookpath_to_imgid_lower else v
        img_call_positions = {img['id']: [] for img in self.images}
        call_counter = 0

        for html_id, html_href, html_text, _ in html_contents:
            if html_id in cover_html_ids or html_href in cover_html_hrefs:
                continue

            try:
                scan_text = _RE_HTML_COMMENT.sub('', html_text)
                for tag_match in _RE_TAG_BLOCK.finditer(scan_text):
                    tag_text = tag_match.group(0)
                    tag_urls = []

                    if _RE_MEDIA_TAG.match(tag_text):
                        for m in _RE_ATTR_IMG_REF.finditer(tag_text):
                            url = m.group(3)
                            if url:
                                tag_urls.append(url)

                        for m in _RE_ATTR_SRCSET.finditer(tag_text):
                            srcset_val = m.group(3) if m.group(2) is not None else m.group(5)
                            if srcset_val:
                                for cand_url, _ in parse_srcset_candidates(srcset_val):
                                    if cand_url:
                                        tag_urls.append(cand_url)

                    for m in _RE_CSS_URL.finditer(tag_text):
                        url = m.group(3) if m.group(2) is not None else m.group(6)
                        if url:
                            url = url.strip()
                            if url:
                                tag_urls.append(url)

                    matched_ids_in_tag = []
                    for raw_url in tag_urls:
                        is_root_abs = raw_url.strip().startswith('/')
                        norm_path, _ = normalize_epub_path(html_href, raw_url)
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
                print(f"解析 HTML {html_href} 中的图片引用失败: {e}")

        digits = max(3, len(str(call_counter)))
        fmt_str = f"p{{:0{digits}d}}"

        final_stems = {}
        for img in selected_imgs:
            img_id = img['id']
            img_href = canonical_epub_path(img['href'])

            if img_id in cover_ids or img_href in cover_hrefs:
                continue

            positions = img_call_positions.get(img_id, [])
            if not positions:
                continue

            stem_parts = [fmt_str.format(pos) for pos in positions[:3]]
            final_stems[img_id] = "_".join(stem_parts) + ("__" if len(positions) > 3 else "")

        return final_stems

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
            return

        target_active = self.threads + 2
        while len(self.active_futures) < target_active and self.process_queue and not self._is_cancelled:
            next_img = self.process_queue[0]
            est_mem = self._estimate_image_mem_bytes(next_img)
            # 按内存预算控制并发峰值：允许至少 1 个超大任务独占执行，避免死锁
            if self.active_futures and (self.inflight_mem_bytes + est_mem > MAX_INFLIGHT_MEM_BYTES):
                break

            img_info = self.process_queue.popleft()
            try:
                raw_data = self.bk.readfile(img_info['id'])
                if raw_data is None:
                    raise ValueError("读取得到空字节数据")
                future = self.executor.submit(self.process_single_image, img_info, opts, raw_data, run_id, result_q)
                self.active_futures[future] = (img_info['id'], est_mem)
                self.inflight_mem_bytes += est_mem
            except Exception as e:
                err_msg = f"读取图片 {img_info['filename']} 失败: {e}"
                print(err_msg)
                result_q.put((False, img_info['id'], err_msg, None, 0, 'error'))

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
        candidate_path = None
        try:
            with tempfile.NamedTemporaryFile(
                mode='wb',
                dir=tdir.name,
                prefix=prefix,
                suffix='.bin',
                delete=False
            ) as tf:
                candidate_path = tf.name
                tf.write(data)
            return candidate_path
        except Exception as e:
            print(f"写入临时文件失败，将回退至内存暂存: {e}")
            if candidate_path and os.path.exists(candidate_path):
                try:
                    os.unlink(candidate_path)
                except Exception:
                    pass
            return None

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

        opts = self._collect_current_opts()
        self.save_prefs()

        selected_imgs = [img for img in self.images if img['selected']]
        if not selected_imgs or not self._has_active_features():
            return

        self._is_processing = True
        self._set_ui_enabled(False)
        self._cleanup_temp_dir()
        self._cached_html_contents = None

        try:
            self.btn_run.config(style="Processing.TButton", state=tk.DISABLED, text="⚙ 准备处理...")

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

            # 单次遍历收集全书已有 Manifest ID 与 Bookpath（并合入本会话历史已删除集合，防跨批次冲突）
            self._existing_ids = set(self._session_deleted_ids)
            self._existing_bookpaths = set(self._session_deleted_bookpaths)
            has_bookpath = hasattr(self.bk, 'id_to_bookpath')
            try:
                for item_id, raw_href, _ in self.bk.manifest_iter():
                    self._existing_ids.add(item_id)
                    bp = self.bk.id_to_bookpath(item_id) if has_bookpath else raw_href
                    if bp:
                        self._existing_bookpaths.add(canonical_epub_path(bp).lower())
            except Exception:
                pass

            self._run_id += 1
            current_run_id = self._run_id

            self.threads = max(1, min(os.cpu_count() or 4, MAX_WORKERS))
            self.executor = ThreadPoolExecutor(max_workers=self.threads)

            result_q = queue.Queue()
            prep_q = queue.Queue()
            self.process_queue = deque(selected_imgs)
            self.active_futures = {}
            self.inflight_mem_bytes = 0

            if opts.get('batch_rename'):
                cover_info = self._get_cover_hrefs_and_ids()
                self._cached_html_contents = self._get_html_and_svg_contents()
                self._prep_status = 'pending'
                self.executor.submit(
                    self._async_prepare, selected_imgs, cover_info, self._cached_html_contents, current_run_id, prep_q
                )
            else:
                self._prep_status = 'done'

            self._fill_executor(opts, current_run_id, result_q)
            if not self._is_cancelled:
                self._check_queue_job = self.root.after(
                    50, lambda: self.check_queue(len(selected_imgs), opts, current_run_id, result_q, prep_q)
                )

        except Exception as setup_err:
            self._run_id += 1
            if self.executor:
                try:
                    self.executor.shutdown(wait=False, cancel_futures=True)
                except TypeError:
                    self.executor.shutdown(wait=False)
                self.executor = None
            self.active_futures = {}
            self.inflight_mem_bytes = 0
            err_msg = f"初始化处理任务失败: {setup_err}\n{traceback.format_exc()}"
            print(err_msg)
            self.error_details.append(err_msg)
            self._is_processing = False
            self._show_error_summary()
            self._cleanup_temp_dir()
            self._set_ui_enabled(True)

    def _async_prepare(self, selected_imgs, cover_info, html_contents, run_id, prep_q):
        if self._is_cancelled or run_id != self._run_id:
            return
        try:
            stems = self._compute_rename_stems(selected_imgs, cover_info, html_contents)
            if not self._is_cancelled and run_id == self._run_id:
                prep_q.put((True, stems))
        except Exception as e:
            err_msg = f"计算重命名索引异常: {e}\n{traceback.format_exc()}"
            print(err_msg)
            if not self._is_cancelled and run_id == self._run_id:
                prep_q.put((False, err_msg))

    def process_single_image(self, img_info, opts, raw_data, run_id, result_q):
        if self._is_cancelled or run_id != self._run_id:
            return

        orig_len = len(raw_data)
        try:
            new_data, target_fmt, status = encode_single_image(img_info, opts, raw_data)
            if not self._is_cancelled and run_id == self._run_id:
                result_q.put((True, img_info['id'], new_data, target_fmt, orig_len, status))
        except UnidentifiedImageError:
            if not self._is_cancelled and run_id == self._run_id:
                result_q.put((False, img_info['id'], "无法识别的图像格式或图片文件已损坏 (UnidentifiedImageError)", None, orig_len, 'error'))
        except MemoryError:
            if not self._is_cancelled and run_id == self._run_id:
                result_q.put((False, img_info['id'], "图像处理失败：内存不足 (MemoryError)", None, orig_len, 'error'))
        except (OSError, IOError) as os_err:
            if not self._is_cancelled and run_id == self._run_id:
                result_q.put((False, img_info['id'], f"图像解码/读取失败，数据可能损坏或不完整: {os_err}", None, orig_len, 'error'))
        except ValueError as val_err:
            if not self._is_cancelled and run_id == self._run_id:
                result_q.put((False, img_info['id'], f"图像参数校验失败: {val_err}", None, orig_len, 'error'))
        except Exception as e:
            if not self._is_cancelled and run_id == self._run_id:
                result_q.put((False, img_info['id'], f"未知处理异常: {e}\n{traceback.format_exc()}", None, orig_len, 'error'))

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
                    self._prep_status = 'done'
                else:
                    self._prep_status = 'failed'
                    if prep_payload:
                        self.error_details.append(prep_payload)
            except queue.Empty:
                if not self._is_cancelled and run_id == self._run_id:
                    self.btn_run.config(text="⚙ 正在计算重命名...")
                    self._check_queue_job = self.root.after(
                        50, lambda: self.check_queue(total, opts, run_id, result_q, prep_q)
                    )
                return

        if self._prep_status == 'failed':
            # 递增 _run_id 使本批次尚未退出的旧工作线程立即失效，杜绝跨批次污染新队列
            self._run_id += 1
            if self.executor:
                try:
                    self.executor.shutdown(wait=False, cancel_futures=True)
                except TypeError:
                    self.executor.shutdown(wait=False)
                self.executor = None
            self.active_futures.clear()
            self.inflight_mem_bytes = 0
            self._is_processing = False
            self.btn_run.config(style="Error.TButton", text="❌ 准备失败")
            self._show_error_summary()
            self._cleanup_temp_dir()
            self._set_ui_enabled(True)
            return

        has_bookpath = hasattr(self.bk, 'id_to_bookpath')
        has_id_props = hasattr(self.bk, 'id_to_properties')
        rename_stems = self._rename_stems

        try:
            while not self._is_cancelled and run_id == self._run_id:
                success, img_id, result, target_fmt, orig_len, status = result_q.get_nowait()
                self.processed_count += 1

                if not success:
                    self.error_count += 1
                    err_msg = f"处理图片 {img_id} 失败: {result}"
                    print(err_msg)
                    self.error_details.append(err_msg)
                    continue

                new_len = len(result) if result is not None else orig_len

                try:
                    old_href = canonical_epub_path(self.bk.id_to_href(img_id))
                    old_bookpath = canonical_epub_path(self.bk.id_to_bookpath(img_id)) if has_bookpath else old_href

                    old_basename = posixpath.basename(old_bookpath)
                    old_bookpath_dir = posixpath.dirname(old_bookpath)
                    old_href_dir = posixpath.dirname(old_href)

                    old_raw_ext = old_basename.rsplit('.', 1)[-1] if '.' in old_basename else ''
                    old_ext = old_raw_ext.upper() if old_raw_ext else 'PNG'
                    if old_ext == 'JPG':
                        old_ext = 'JPEG'

                    target_fmt_norm = (target_fmt or old_ext).upper()
                    if target_fmt_norm == 'JPG':
                        target_fmt_norm = 'JPEG'

                    fmt_changed = bool(opts.get('do_conv')) and (target_fmt_norm != old_ext) and (result is not None)
                    is_batch_renamed = bool(opts.get('batch_rename')) and (img_id in rename_stems)

                    if fmt_changed:
                        new_ext = 'jpg' if target_fmt_norm == 'JPEG' else target_fmt_norm.lower()
                    else:
                        new_ext = old_raw_ext if old_raw_ext else ('jpg' if target_fmt_norm == 'JPEG' else target_fmt_norm.lower())

                    name_part = rename_stems[img_id] if is_batch_renamed else (old_basename.rsplit('.', 1)[0] if '.' in old_basename else old_basename)

                    candidate_basename = f"{name_part}.{new_ext}" if new_ext else name_part
                    candidate_bookpath = canonical_epub_path(posixpath.join(old_bookpath_dir, candidate_basename)) if old_bookpath_dir else candidate_basename
                    candidate_href = canonical_epub_path(posixpath.join(old_href_dir, candidate_basename)) if old_href_dir else candidate_basename

                    if candidate_bookpath != old_bookpath:
                        # 需要变更文件名/扩展名：先暂存，全部完成后统一预释放旧路径再消解冲突
                        temp_path = None
                        if result is not None:
                            temp_path = self._write_temp_bytes(result, prefix="tmp_")
                            if temp_path is not None:
                                result = None

                        old_props = self.bk.id_to_properties(img_id) if has_id_props else None
                        old_fallback = self.bk.id_to_fallback(img_id) if hasattr(self.bk, 'id_to_fallback') else None
                        old_overlay = self.bk.id_to_overlay(img_id) if hasattr(self.bk, 'id_to_overlay') else None
                        old_mime = None
                        if hasattr(self.bk, 'id_to_mime'):
                            try:
                                old_mime = self.bk.id_to_mime(img_id)
                            except Exception:
                                pass
                        if not old_mime:
                            old_mime = get_image_mime(old_basename)

                        self.staged_renames.append({
                            'id': img_id,
                            'old_href': old_href,
                            'old_bookpath': old_bookpath,
                            'old_href_dir': old_href_dir,
                            'old_bookpath_dir': old_bookpath_dir,
                            'old_mime': old_mime,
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
                    elif result is not None:
                        # 原地覆盖同样暂存至临时文件，待全批次无错后统一提交，避免部分失败产生半提交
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
        self.btn_run.config(text=f"⚙ 处理进度 {progress_percent}%")

        self._fill_executor(opts, run_id, result_q)

        if self.processed_count >= total:
            if self.executor:
                try:
                    self.executor.shutdown(wait=False, cancel_futures=True)
                except TypeError:
                    self.executor.shutdown(wait=False)
                self.executor = None

            if (self.staged_inplace or self.staged_renames) and self.error_count == 0:
                try:
                    self._commit_all_staged_changes()
                except Exception as commit_exc:
                    self.fatal_error = True
                    err_msg = (
                        f"提交变更时发生错误: {commit_exc}\n"
                        f"关闭本插件窗口后，Sigil 将自动丢弃本次所有变更以保护原电子书。"
                    )
                    print(err_msg)
                    self.error_count += 1
                    self.error_details.append(err_msg)
            elif (self.staged_inplace or self.staged_renames) and self.error_count > 0:
                self.error_details.append("由于部分图片处理失败，已自动跳过本批次全部写入与文件名变更，原电子书未被修改。")

            self._cleanup_temp_dir()
            self._cached_html_contents = None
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
                    summary_msg = (
                        f"图片处理完成并已刷入 Sigil 缓冲区！\n\n"
                        f"• 处理写入：{self.success_count} 张  |  跳过：{self.skipped_count + self.kept_orig_count} 张{skip_detail}\n"
                        f"• 体积变化：{format_bytes(self.total_orig_bytes)} → {format_bytes(self.total_new_bytes)}（{delta_str}）\n\n"
                        f"提示：关闭本插件窗口后，Sigil 主界面将自动刷新并呈现最新更改。"
                    )
                    messagebox.showinfo("处理完成", summary_msg, parent=self.root)

                if self.fatal_error:
                    self.btn_run.config(style="Error.TButton", state=tk.DISABLED, text="❌ 提交异常，请关闭窗口")
                else:
                    self.init_data()
                    self._set_ui_enabled(True)
                    self.refresh_tree()
                    self.update_states()
        elif not self._is_cancelled and run_id == self._run_id:
            self._check_queue_job = self.root.after(
                50, lambda: self.check_queue(total, opts, run_id, result_q, prep_q)
            )

    def _resolve_staged_renames(self):
        """安全消解改名冲突：禁止复用旧 ID 与历史已删路径，校验 MIME 兼容性及旧版 addfile 重名风险"""
        self.staged_add_delete = []
        self.staged_id_map = {}
        self.staged_href_map = {}
        self.staged_bookpath_map = {}

        has_addbookpath = hasattr(self.bk, 'addbookpath')
        vacating_bp_to_mime = {}
        for item in self.staged_renames:
            old_bp_low = item['old_bookpath'].lower()
            vacating_bp_to_mime[old_bp_low] = normalize_image_mime(
                item.get('old_mime') or get_image_mime(item['old_bookpath'])
            )
            # 永不释放旧 ID（避免同 ID 先删后增）；仅对非本会话历史删除的旧路径预释放占位
            if old_bp_low not in self._session_deleted_bookpaths:
                self._existing_bookpaths.discard(old_bp_low)

        # 旧版 Sigil 回退 addfile 时会统一写入默认目录，需按 basename 全局去重防跨子目录互相覆盖
        existing_basenames = set()
        if not has_addbookpath:
            for bp_low in self._existing_bookpaths:
                existing_basenames.add(posixpath.basename(bp_low))

        for item in self.staged_renames:
            name_part = item['name_part']
            new_ext = item['new_ext']
            old_bookpath_dir = item['old_bookpath_dir']
            old_href_dir = item['old_href_dir']

            clean_stem = re.sub(r'[^\w\-]', '_', name_part)
            base_new_id = f"img_{clean_stem}_{new_ext}" if new_ext else f"img_{clean_stem}"
            new_id = base_new_id
            id_counter = 1
            while new_id in self._existing_ids:
                new_id = f"{base_new_id}_{id_counter}"
                id_counter += 1
            self._existing_ids.add(new_id)

            new_basename = item['candidate_basename']
            new_bookpath = item['candidate_bookpath']
            new_href = item['candidate_href']
            target_mime = normalize_image_mime(get_image_mime(new_basename))
            href_counter = 1

            def _is_path_blocked(bp_low, base_low):
                if bp_low in self._existing_bookpaths or bp_low in self._session_deleted_bookpaths:
                    return True
                # 若命中待释放旧路径但 MIME 不兼容，禁止复用（否则会退化为同路径先删后增导致丢图）
                if bp_low in vacating_bp_to_mime and vacating_bp_to_mime[bp_low] != target_mime:
                    return True
                if not has_addbookpath and base_low in existing_basenames:
                    return True
                return False

            while _is_path_blocked(new_bookpath.lower(), new_basename.lower()):
                new_basename = f"{name_part}_{href_counter}.{new_ext}" if new_ext else f"{name_part}_{href_counter}"
                new_bookpath = canonical_epub_path(posixpath.join(old_bookpath_dir, new_basename)) if old_bookpath_dir else new_basename
                new_href = canonical_epub_path(posixpath.join(old_href_dir, new_basename)) if old_href_dir else new_basename
                href_counter += 1

            self._existing_bookpaths.add(new_bookpath.lower())
            if not has_addbookpath:
                existing_basenames.add(new_basename.lower())

            self.staged_id_map[item['id']] = new_id
            self.staged_href_map[item['old_href']] = new_href
            self.staged_bookpath_map[item['old_bookpath']] = new_bookpath
            self.staged_add_delete.append({
                'id': item['id'],
                'old_href': item['old_href'],
                'old_bookpath': item['old_bookpath'],
                'old_mime': item.get('old_mime'),
                'new_id': new_id,
                'new_basename': new_basename,
                'new_bookpath': new_bookpath,
                'properties': item['properties'],
                'fallback': item['fallback'],
                'overlay': item['overlay'],
                'temp_path': item['temp_path'],
                'data': item['data'],
            })

    def _commit_all_staged_changes(self):
        """原子化统一提交本批次原地覆盖与改名/格式转换变更"""
        for item in self.staged_inplace:
            data = self._read_staged_bytes(item)
            if not data:
                raise RuntimeError(f"未找到待覆盖图片 '{item['id']}' 的有效非空字节数据")
            self.bk.writefile(item['id'], data)
            item['data'] = None
            self.has_modified = True
            self.success_count += 1

        if self.staged_renames:
            self._resolve_staged_renames()
            self._commit_renames_and_refs()

    def _commit_renames_and_refs(self):
        """提交改名/格式转换图片并更新全书 HTML/CSS/SVG 引用与 OPF 封面元数据（异常交由 Sigil 机制丢弃）"""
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
            target_mime = normalize_image_mime(get_image_mime(item['new_basename']))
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

        # 3. 仅删除未被复用的旧文件（保证 deleted 与 added/modified 路径集合完全不相交）
        self.has_modified = True
        for item in to_delete_items:
            self.bk.deletefile(item['id'])
            self._session_deleted_ids.add(item['id'])
            self._session_deleted_bookpaths.add(item['old_bookpath'].lower())

        # 4a. 对复用旧路径的条目执行原地 writefile 覆写
        for item, occupant in reuse_inplace_items:
            data = self._read_staged_bytes(item)
            if not data:
                raise RuntimeError(f"未找到新图片 '{item['new_basename']}' 的有效非空字节数据")
            reuse_id = occupant['id']
            self.bk.writefile(reuse_id, data)

            props = item.get('properties')
            fallback = item.get('fallback')
            overlay = item.get('overlay')
            if (
                props != occupant.get('properties')
                or fallback != occupant.get('fallback')
                or overlay != occupant.get('overlay')
            ) and hasattr(self.bk, 'set_manifest_epub3_attributes'):
                try:
                    self.bk.set_manifest_epub3_attributes(
                        reuse_id,
                        properties=props,
                        fallback=fallback,
                        overlay=overlay
                    )
                except Exception:
                    pass

            self.staged_id_map[item['id']] = reuse_id
            self.staged_href_map[item['old_href']] = occupant['old_href']
            self.staged_bookpath_map[item['old_bookpath']] = occupant['old_bookpath']
            item['data'] = None
            self.success_count += 1

        # 4b. 逐个流式添加全新路径的新文件，同时完整保留 EPUB 3 Manifest properties / fallback / overlay
        is_standard = hasattr(self.bk, 'epub_is_standard') and self.bk.epub_is_standard()
        default_img_folder = ""
        if is_standard and hasattr(self.bk, 'group_to_folders'):
            try:
                img_folders = self.bk.group_to_folders('Images')
                if img_folders:
                    default_img_folder = canonical_epub_path(img_folders[0])
            except Exception:
                pass

        for item in truly_new_items:
            data = self._read_staged_bytes(item)
            if not data:
                raise RuntimeError(f"未找到新图片 '{item['new_basename']}' 的有效非空字节数据")
            mime_type = get_image_mime(item['new_basename'])
            props = item.get('properties')
            fallback = item.get('fallback')
            overlay = item.get('overlay')
            new_id = item['new_id']
            item_dir = posixpath.dirname(canonical_epub_path(item['new_bookpath']))

            has_addbookpath = hasattr(self.bk, 'addbookpath')
            use_addfile = hasattr(self.bk, 'addfile') and (
                not has_addbookpath
                or (
                    is_standard
                    and bool(default_img_folder)
                    and item_dir == default_img_folder
                    and bool(props or fallback or overlay)
                )
            )
            if use_addfile:
                addfile_kwargs = {'mime': mime_type}
                try:
                    sig_params = inspect.signature(self.bk.addfile).parameters
                    if props and 'properties' in sig_params:
                        addfile_kwargs['properties'] = props
                    if fallback and 'fallback' in sig_params:
                        addfile_kwargs['fallback'] = fallback
                    if overlay and 'overlay' in sig_params:
                        addfile_kwargs['overlay'] = overlay
                except (TypeError, ValueError):
                    pass
                self.bk.addfile(new_id, item['new_basename'], data, **addfile_kwargs)
            else:
                addbp_kwargs = {'mime': mime_type}
                try:
                    sig_params = inspect.signature(self.bk.addbookpath).parameters
                    if props and 'properties' in sig_params:
                        addbp_kwargs['properties'] = props
                    if fallback and 'fallback' in sig_params:
                        addbp_kwargs['fallback'] = fallback
                    if overlay and 'overlay' in sig_params:
                        addbp_kwargs['overlay'] = overlay
                except (TypeError, ValueError):
                    pass

                self.bk.addbookpath(new_id, item['new_bookpath'], data, **addbp_kwargs)

                # 若当前 Sigil 版本的公开 API addbookpath 仍不支持写入 EPUB 3 属性，不触碰内部 _w，仅记录明确警告
                lost_attrs = []
                if props and (not hasattr(self.bk, 'id_to_properties') or self.bk.id_to_properties(new_id) != props):
                    lost_attrs.append(f"properties='{props}'")
                if fallback and (not hasattr(self.bk, 'id_to_fallback') or self.bk.id_to_fallback(new_id) != fallback):
                    lost_attrs.append(f"fallback='{fallback}'")
                if overlay and (not hasattr(self.bk, 'id_to_overlay') or self.bk.id_to_overlay(new_id) != overlay):
                    lost_attrs.append(f"media-overlay='{overlay}'")
                if lost_attrs:
                    self.error_details.append(
                        f"非标准目录图片 '{item['new_bookpath']}' 通过 Sigil 公开 API (addbookpath) 写入后无法保留 EPUB 3 属性 "
                        f"({', '.join(lost_attrs)})，请在关闭插件后于 Sigil 中手动补回（如右键设为封面）。"
                    )
            # 以 Sigil 实际写入后的 href / bookpath 为准回填映射，防止旧版回退 addfile 时目录变化导致引用失配
            try:
                actual_href = self.bk.id_to_href(new_id)
                if actual_href:
                    self.staged_href_map[item['old_href']] = canonical_epub_path(actual_href)
            except Exception:
                pass
            if hasattr(self.bk, 'id_to_bookpath'):
                try:
                    actual_bp = self.bk.id_to_bookpath(new_id)
                    if actual_bp:
                        self.staged_bookpath_map[item['old_bookpath']] = canonical_epub_path(actual_bp)
                except Exception:
                    pass

            item['data'] = None
            self.success_count += 1

        # 4. 更新全书 HTML / CSS / SVG 引用与 OPF 元数据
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

        def _resolve_new_url(raw_url, current_file_href):
            is_root_abs = raw_url.strip().startswith('/')
            _, raw_extra_suffix = split_url_suffix(raw_url)
            norm_path, _ = normalize_epub_path(current_file_href, raw_url)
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

        def _url_replacer(match, current_file_href):
            prefix, quote1, href, suffix = match.groups()
            new_href = _resolve_new_url(href, current_file_href)
            return f"{prefix}{quote1}{new_href}{suffix}"

        def _css_url_replacer(match, current_file_href):
            prefix = match.group(1)
            if match.group(2) is not None:
                quote1, href, suffix = match.group(2), match.group(3), match.group(4)
                new_href = _resolve_new_url(href, current_file_href)
                return f"{prefix}{quote1}{new_href}{suffix}"
            href, suffix = match.group(6), match.group(7)
            stripped = href.strip()
            new_href = _resolve_new_url(stripped, current_file_href)
            if new_href == stripped:
                return match.group(0)
            return f"{prefix}{new_href}{suffix}"

        def _srcset_attr_replacer(match, current_file_href):
            prefix = match.group(1)
            if match.group(2) is not None:
                quote1, srcset_val, quote2 = match.group(2), match.group(3), match.group(4)
            else:
                quote1, srcset_val, quote2 = "", match.group(5), ""

            if not srcset_val:
                return match.group(0)

            parsed = parse_srcset_candidates(srcset_val)
            if not parsed:
                return match.group(0)

            new_candidates = []
            for raw_url, desc in parsed:
                updated_url = _resolve_new_url(raw_url, current_file_href)
                new_candidates.append(f"{updated_url} {desc}" if desc else updated_url)

            return f"{prefix}{quote1}{', '.join(new_candidates)}{quote2}"

        def _media_tag_replacer(match, current_file_href):
            tag = match.group(0)
            tag = _RE_ATTR_IMG_REF.sub(lambda m: _url_replacer(m, current_file_href), tag)
            tag = _RE_ATTR_SRCSET.sub(lambda m: _srcset_attr_replacer(m, current_file_href), tag)
            return tag

        # 复用已缓存的 HTML / SVG 内容，避免重复读盘
        html_svg_items = self._cached_html_contents if self._cached_html_contents is not None else self._get_html_and_svg_contents()
        for file_id, file_href, text, is_bytes in html_svg_items:
            new_text = _RE_REF_TAG.sub(lambda m, h=file_href: _media_tag_replacer(m, h), text)
            new_text = _RE_CSS_URL.sub(lambda m, h=file_href: _css_url_replacer(m, h), new_text)

            if new_text != text:
                new_text = update_xml_encoding_header(new_text, "utf-8")
                self.bk.writefile(file_id, new_text.encode('utf-8') if is_bytes else new_text)

        if hasattr(self.bk, 'css_iter'):
            for css_id, raw_css_href in self.bk.css_iter():
                css_href = canonical_epub_path(raw_css_href)
                css_data = self.bk.readfile(css_id)
                if not css_data:
                    continue
                text, is_bytes = safe_decode_text(css_data)

                new_text = _RE_CSS_URL.sub(lambda m, h=css_href: _css_url_replacer(m, h), text)

                if new_text != text:
                    self.bk.writefile(css_id, new_text.encode('utf-8') if is_bytes else new_text)

        if self.staged_id_map:
            metadata = self.bk.getmetadataxml()
            if metadata:
                def _meta_replacer(m):
                    tag = m.group(0)
                    c_match = _RE_META_CONTENT.search(tag)
                    if c_match:
                        old_id = c_match.group(2)
                        if old_id in self.staged_id_map:
                            return tag[:c_match.start(2)] + self.staged_id_map[old_id] + tag[c_match.end(2):]
                    return tag

                new_metadata = _RE_COVER_META_1.sub(_meta_replacer, metadata)
                if new_metadata == metadata:
                    new_metadata = _RE_COVER_META_2.sub(_meta_replacer, metadata)

                if new_metadata != metadata:
                    self.bk.setmetadataxml(new_metadata)

    def _show_error_summary(self):
        if not self.error_details or self._is_cancelled:
            return

        err_win = tk.Toplevel(self.root)
        err_win.title("⚠️ 插件处理异常汇总")
        err_win.configure(background=self.theme['bg'])
        err_win.geometry("680x440")
        err_win.minsize(550, 320)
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
        win_x = self.root.winfo_x() + (self.root.winfo_width() - 680) // 2
        win_y = self.root.winfo_y() + (self.root.winfo_height() - 440) // 2
        err_win.geometry(f"+{max(0, win_x)}+{max(0, win_y)}")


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

        info_text = (
            f"具体拦截原因: {err_msg}\n\n"
            f"请按下 Win+R 打开 [cmd] 命令行 (macOS 请使用终端)，\n"
            f"复制并执行下方的自动修复指令将依赖装入插件目录中："
        )
        tk.Label(top_frame, text=info_text, justify=tk.LEFT, font=ui_font).pack(anchor=tk.W)

        cmd_str = f'pip install Pillow --target="{str(_VENDOR_DIR)}"'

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

    try:
        root = tk.Tk()
        app = CompressApp(root, bk)
        root.protocol("WM_DELETE_WINDOW", lambda: app.close_app(from_window_close=True))
        root.mainloop()
        return -1 if (app.fatal_error or app.discard_changes) else 0
    except Exception:
        print(traceback.format_exc())
        return -1


if __name__ == "__main__":
    print("此脚本作为 Sigil 插件设计。请在 Sigil 环境中将其作为插件运行。")