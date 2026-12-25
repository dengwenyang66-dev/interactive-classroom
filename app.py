#!/usr/bin/env python3
"""Classroom interaction platform.

Roles: admin creates teachers; teachers own classrooms, lessons, materials and
custom task cards; students register, join by invite code, answer task cards.
No timing, scoring or correct-answer checking: task cards collect interaction
information and the teacher publishes the complete questions and answers.
Standard library only, SQLite backed, suitable for a small VPS.
"""
import hashlib
import hmac
import html
import json
import mimetypes
import os
import re
import secrets
import sqlite3
import time
from datetime import datetime, timedelta, timezone
from http import cookies
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, quote, unquote, urlparse

BASE_DIR = Path(__file__).resolve().parent
DB_PATH = Path(os.environ.get("CLASSROOM_DB", BASE_DIR / "data" / "classroom.db"))
UPLOAD_DIR = Path(os.environ.get("CLASSROOM_UPLOADS", BASE_DIR / "data" / "uploads"))
HOST = os.environ.get("COURSE_HOST", "127.0.0.1")
PORT = int(os.environ.get("COURSE_PORT", "18080"))
SITE_NAME = os.environ.get("CLASSROOM_SITE_NAME", "互动教室")
APP_VERSION = "0.2.0"
COOKIE_SECURE = os.environ.get("COURSE_COOKIE_SECURE", "0") == "1"
SESSION_DAYS = 30
MAX_REQUEST = 62 * 1024 * 1024
MAX_MATERIAL = 50 * 1024 * 1024
MAX_ANSWER_IMAGE = 10 * 1024 * 1024
LOGIN_ATTEMPTS = {}
COMPONENT_TYPES = {
    "display_text": "说明文字（学生只看）",
    "display_image": "说明图片链接（学生只看）",
    "single": "单选",
    "multiple": "多选",
    "boolean": "判断（是/否）",
    "short_text": "短文字",
    "long_text": "长文字",
    "image_upload": "拍照/上传图片",
    "rating": "评分选择（1-5）",
    "checkbox": "勾选确认",
}
MATERIAL_EXTS = {
    ".pdf": "pdf", ".ppt": "ppt", ".pptx": "ppt",
    ".jpg": "image", ".jpeg": "image", ".png": "image", ".gif": "image", ".webp": "image",
    ".mp4": "video", ".webm": "video", ".mov": "video", ".m4v": "video",
}

CSS = r"""
:root{
--bg:#eef2f7;--surface:#fff;--surface2:#f8fafc;--ink:#0f1f38;--ink2:#34465e;--muted:#68788d;--line:#dbe4ef;
--brand:#0e7c6b;--brand-dark:#0a5f52;--brand-soft:#e6f5f1;--navy:#102a4c;--navy2:#173d6b;--blue:#2563eb;--blue-soft:#e8effd;
--amber:#d97706;--amber-soft:#fef3d8;--danger:#b42318;--danger-soft:#fef1f0;--ok:#067647;--ok-soft:#e9f9f0;
--radius:18px;--radius-sm:12px;--shadow:0 10px 30px rgba(16,42,76,.08);--shadow-lg:0 24px 60px rgba(16,42,76,.16);
--font:-apple-system,BlinkMacSystemFont,"Segoe UI","PingFang SC","Hiragino Sans GB","Microsoft YaHei",sans-serif}
*{box-sizing:border-box}html{scroll-behavior:smooth}body{margin:0;font-family:var(--font);background:var(--bg);color:var(--ink);line-height:1.55;-webkit-font-smoothing:antialiased}
a{color:inherit;text-decoration:none}a:hover{color:var(--brand-dark)}::selection{background:#bfe8dd}
.wrap{max-width:1200px;margin:0 auto;padding:0 22px}
header{position:sticky;top:0;z-index:50;background:rgba(255,255,255,.92);backdrop-filter:blur(14px);border-bottom:1px solid var(--line)}
.nav{min-height:68px;display:flex;align-items:center;gap:18px;padding:8px 0}
.logo{display:flex;align-items:center;gap:11px;font-size:21px;font-weight:850;letter-spacing:.01em;color:var(--navy);white-space:nowrap}
.logo-mark{width:38px;height:38px;border-radius:11px;background:linear-gradient(140deg,var(--navy2),var(--brand));display:grid;place-items:center;color:#fff;box-shadow:0 8px 18px rgba(14,124,107,.3);flex:none}
.logo-mark svg{width:22px;height:22px}.logo small{display:block;font-size:10.5px;font-weight:600;color:var(--muted);letter-spacing:.22em;line-height:1}
.navlinks{display:flex;gap:6px}.navlinks a,.account-link{padding:8px 13px;border-radius:999px;color:var(--ink2);font-weight:600;font-size:14.5px}
.navlinks a:hover,.account-link:hover{background:var(--brand-soft);color:var(--brand-dark)}
.spacer{flex:1}.user-chip{display:flex;align-items:center;gap:9px}.avatar{width:34px;height:34px;border-radius:50%;background:linear-gradient(140deg,var(--brand),var(--navy2));color:#fff;display:grid;place-items:center;font-weight:800;font-size:15px;flex:none}
.btn{display:inline-flex;align-items:center;justify-content:center;gap:8px;border:1px solid transparent;border-radius:12px;padding:11px 20px;background:var(--brand);color:#fff;font-weight:700;cursor:pointer;font-size:15px;font-family:inherit;transition:transform .12s,box-shadow .12s,background .12s;box-shadow:0 6px 16px rgba(14,124,107,.22)}
.btn:hover{background:var(--brand-dark);color:#fff;transform:translateY(-1px)}.btn:active{transform:translateY(0)}
.btn.secondary{background:#fff;color:var(--ink2);border-color:var(--line);box-shadow:none}.btn.secondary:hover{border-color:#b9c9dc;background:var(--surface2);color:var(--ink)}
.btn.blue{background:var(--blue);box-shadow:0 6px 16px rgba(37,99,235,.25)}.btn.danger{background:#fff;color:var(--danger);border-color:#f2c4bf;box-shadow:none}
.btn.danger:hover{background:var(--danger-soft);color:var(--danger)}.btn.small{padding:8px 14px;font-size:14px;border-radius:10px}
.btn.big{width:100%;padding:16px;font-size:17.5px;border-radius:14px}.btn[disabled]{opacity:.65;pointer-events:none}
.btn .spin{width:16px;height:16px;border:2.5px solid rgba(255,255,255,.4);border-top-color:#fff;border-radius:50%;animation:rot .7s linear infinite}
@keyframes rot{to{transform:rotate(360deg)}}
.hero{position:relative;overflow:hidden;background:linear-gradient(125deg,#0d2445 0%,#14406e 52%,#0e7c6b 130%);color:#fff;padding:64px 0 72px}
.hero::after{content:"";position:absolute;inset:auto -120px -220px auto;width:520px;height:520px;border-radius:50%;background:radial-gradient(circle,rgba(94,234,212,.28),transparent 65%)}
.hero-grid{position:relative;z-index:1;display:grid;grid-template-columns:1.15fr .85fr;gap:48px;align-items:center}
.eyebrow{display:inline-flex;align-items:center;gap:8px;padding:6px 13px;border:1px solid rgba(255,255,255,.32);border-radius:999px;font-size:13px;font-weight:700;letter-spacing:.06em;background:rgba(255,255,255,.1)}
.hero h1{font-size:clamp(36px,5.2vw,58px);line-height:1.12;margin:20px 0 16px;letter-spacing:-.01em}
.hero h1 em{font-style:normal;color:#5eead4}.hero p{font-size:17.5px;color:#d7e5f4;line-height:1.75;max-width:600px;margin:0 0 28px}
.hero .btn{background:#fff;color:var(--navy);box-shadow:0 10px 24px rgba(0,0,0,.22)}.hero .btn:hover{background:#eaf6f2;color:var(--navy)}
.hero .btn.secondary{background:transparent;color:#fff;border-color:rgba(255,255,255,.45)}.hero .btn.secondary:hover{background:rgba(255,255,255,.12);color:#fff}
.hero-points{display:flex;gap:22px;flex-wrap:wrap;margin-top:30px;color:#c9dcee;font-size:14px;font-weight:600}
.hero-points span{display:flex;align-items:center;gap:7px}.hero-points i{width:7px;height:7px;border-radius:50%;background:#5eead4;flex:none}
.mock{background:rgba(255,255,255,.97);color:var(--ink);border-radius:22px;padding:24px;box-shadow:var(--shadow-lg);transform:rotate(1.2deg)}
.mock-head{display:flex;align-items:center;justify-content:space-between;margin-bottom:6px}.mock h3{margin:0;font-size:19px}
.mock .q{font-size:17px;font-weight:750;margin:14px 0 4px}.mock-opt{border:2px solid var(--line);border-radius:13px;padding:13px 15px;margin:9px 0;font-weight:650;color:var(--ink2)}
.mock-opt.on{border-color:var(--brand);background:var(--brand-soft);color:var(--brand-dark)}
.mock-bar{height:9px;background:#e6edf5;border-radius:999px;overflow:hidden;margin:16px 0 8px}.mock-bar i{display:block;height:100%;width:78%;background:linear-gradient(90deg,var(--brand),#2dd4bf)}
.section{padding:38px 0 46px}.sectionhead{display:flex;align-items:flex-end;justify-content:space-between;gap:18px;margin-bottom:22px;flex-wrap:wrap}
.sectionhead h2{margin:0;font-size:30px;letter-spacing:-.01em;color:var(--navy)}.sectionhead .sub{color:var(--muted);margin:6px 0 0}
.page-band{background:linear-gradient(120deg,var(--navy),var(--navy2) 60%,#0f6a5c);color:#fff;border-radius:22px;padding:30px 32px;margin-bottom:24px;box-shadow:var(--shadow);position:relative;overflow:hidden}
.page-band::after{content:"";position:absolute;right:-70px;top:-90px;width:280px;height:280px;border-radius:50%;background:radial-gradient(circle,rgba(94,234,212,.32),transparent 65%)}
.page-band h2{color:#fff;font-size:31px;margin:10px 0 6px;position:relative;z-index:1}.page-band p{color:#cfdff0;margin:0;position:relative;z-index:1}
.page-band .badge{background:rgba(255,255,255,.16);color:#bff3e4}.page-band .actions{position:relative;z-index:1}
.grid{display:grid;grid-template-columns:repeat(3,1fr);gap:20px}.grid2{display:grid;grid-template-columns:1fr 1fr;gap:20px}
.card,.panel{background:var(--surface);border:1px solid var(--line);border-radius:var(--radius);box-shadow:var(--shadow)}
.card{padding:24px;transition:transform .15s,box-shadow .15s}.card:hover{transform:translateY(-3px);box-shadow:var(--shadow-lg)}
.panel{padding:28px}.card h3{margin:0 0 8px;font-size:20.5px;color:var(--navy)}.panel h3{color:var(--navy)}
.feature-ico,.empty-ico{width:48px;height:48px;border-radius:14px;display:grid;place-items:center;background:var(--brand-soft);color:var(--brand-dark);margin-bottom:16px}
.feature-ico svg,.empty-ico svg{width:25px;height:25px}.feature-ico.blue{background:var(--blue-soft);color:var(--blue)}.feature-ico.amber{background:var(--amber-soft);color:var(--amber)}
.muted{color:var(--muted)}.hint{color:var(--muted);font-size:13px;line-height:1.6}.meta{display:flex;gap:8px;flex-wrap:wrap;color:var(--ink2);font-size:13.5px;margin-top:14px}
.meta span{background:var(--surface2);border:1px solid var(--line);padding:5px 11px;border-radius:999px;font-weight:600}
.badge{display:inline-flex;align-items:center;gap:6px;padding:5px 12px;border-radius:999px;background:var(--brand-soft);color:var(--brand-dark);font-size:13px;font-weight:750}
.badge.warn{background:var(--amber-soft);color:#92400e}.badge.blue{background:var(--blue-soft);color:#1d4fb8}.badge.gray{background:#e9eef5;color:var(--ink2)}
.badge .dot{width:7px;height:7px;border-radius:50%;background:currentColor}
input,select,textarea{width:100%;border:1.5px solid #cbd8e6;border-radius:12px;padding:12.5px 15px;font:inherit;background:#fff;color:var(--ink);transition:border-color .12s,box-shadow .12s}
input:focus,select:focus,textarea:focus{outline:none;border-color:var(--brand);box-shadow:0 0 0 4px rgba(14,124,107,.14)}
textarea{min-height:96px;resize:vertical}label{display:block;font-weight:700;margin:17px 0 7px;color:var(--ink2);font-size:14.5px}
.formgrid{display:grid;grid-template-columns:1fr 1fr;gap:0 18px}.full{grid-column:1/-1}
.check{display:flex;align-items:center;gap:10px;margin-top:18px;font-weight:650;cursor:pointer}.check input{width:19px;height:19px;accent-color:var(--brand)}
.alert{display:flex;gap:11px;align-items:flex-start;border-radius:14px;padding:15px 18px;margin:18px 0;line-height:1.6;font-weight:600}
.alert.ok{background:var(--ok-soft);color:var(--ok);border:1px solid #a9e8c5}.alert.err{background:var(--danger-soft);color:var(--danger);border:1px solid #f5c6c1}
.alert .a-ico{flex:none;width:22px;height:22px;border-radius:50%;display:grid;place-items:center;background:currentColor;color:#fff;font-size:13px;font-weight:900;margin-top:1px}
.alert.ok .a-ico{color:var(--ok-soft)}.alert.err .a-ico{color:var(--danger-soft)}
.auth-wrap{display:grid;grid-template-columns:1fr 1fr;gap:0;max-width:1020px;margin:44px auto;border-radius:24px;overflow:hidden;box-shadow:var(--shadow-lg);border:1px solid var(--line);background:#fff}
.auth-side{background:linear-gradient(150deg,var(--navy),var(--navy2) 55%,#0f6a5c);color:#fff;padding:44px 40px;display:flex;flex-direction:column;justify-content:center}
.auth-side h2{font-size:31px;line-height:1.3;margin:18px 0 12px}.auth-side p{color:#cfdff0;line-height:1.75;margin:0}
.auth-side ul{list-style:none;padding:0;margin:26px 0 0;display:grid;gap:13px;color:#e4eef9;font-weight:600}
.auth-side li{display:flex;gap:10px;align-items:center}.auth-side li i{width:22px;height:22px;border-radius:50%;background:rgba(94,234,212,.2);color:#5eead4;display:grid;place-items:center;font-style:normal;font-size:12px;flex:none}
.authbox{padding:44px 42px}.authbox h1{margin:0 0 8px;font-size:29px;color:var(--navy)}
.authbox.center{max-width:540px;margin:44px auto}
.actions{display:flex;gap:10px;flex-wrap:wrap;align-items:center}
table{width:100%;border-collapse:collapse}th,td{text-align:left;padding:13px 10px;border-bottom:1px solid var(--line);vertical-align:top}
th{color:var(--muted);font-size:13px;letter-spacing:.04em}tr:last-child td{border-bottom:none}
.table-scroll{overflow-x:auto}
.stats{display:grid;grid-template-columns:repeat(4,1fr);gap:16px}.stat{background:#fff;border:1px solid var(--line);border-radius:16px;padding:22px;box-shadow:var(--shadow)}
.stat b{font-size:33px;display:block;color:var(--navy);line-height:1.15}.stat span{color:var(--muted);font-weight:600;font-size:14px}
.invite{font-size:34px;letter-spacing:.22em;font-weight:900;background:linear-gradient(120deg,var(--brand-soft),var(--blue-soft));border:1.5px dashed #6fc7b4;color:var(--navy);border-radius:16px;padding:18px 10px 18px 22px;text-align:center;font-family:ui-monospace,SFMono-Regular,Menlo,monospace}
.lessonrow,.materialrow,.taskrow{display:flex;align-items:center;gap:16px;padding:18px 6px;border-bottom:1px solid var(--line)}
.lessonrow:last-child,.taskrow:last-child{border-bottom:none}
.row-ico{width:46px;height:46px;border-radius:13px;background:var(--blue-soft);color:var(--blue);display:grid;place-items:center;flex:none}
.row-ico svg{width:23px;height:23px}.row-ico.teal{background:var(--brand-soft);color:var(--brand-dark)}.row-ico.amber{background:var(--amber-soft);color:var(--amber)}
.grow{flex:1;min-width:0}.grow b{font-size:17px;color:var(--navy)}
.empty{padding:46px 30px;text-align:center;color:var(--muted)}.empty-ico{margin:0 auto 14px;width:56px;height:56px;border-radius:17px}
.empty b{display:block;color:var(--ink2);font-size:17px;margin-bottom:5px}
.taskcard{max-width:820px;margin:0 auto;padding:0;overflow:hidden}
.taskcard-head{background:linear-gradient(120deg,var(--navy),#0f6a5c);color:#fff;padding:26px 32px}
.taskcard-head h2{margin:10px 0 4px;font-size:27px;color:#fff}.taskcard-head p{margin:0;color:#cfdff0}
.taskcard-body{padding:8px 32px 32px}
.component{margin:26px 0}.component h3{font-size:20px;line-height:1.5;margin:0 0 10px;color:var(--navy)}
.q-num{display:inline-grid;place-items:center;width:27px;height:27px;border-radius:9px;background:var(--brand-soft);color:var(--brand-dark);font-size:14px;font-weight:850;margin-right:9px;vertical-align:2px}
.required{color:var(--danger)}
.choice{display:flex;align-items:center;gap:12px;border:2px solid var(--line);border-radius:15px;padding:17px 18px;margin:11px 0;cursor:pointer;font-size:17px;font-weight:650;background:#fff;transition:border-color .12s,background .12s}
.choice:hover{border-color:#8fd3c2;background:#fbfffd}.choice:has(input:checked){border-color:var(--brand);background:var(--brand-soft);color:var(--brand-dark)}
.choice input{width:21px;height:21px;accent-color:var(--brand);flex:none;margin:0}
.answer{background:var(--surface2);border:1px solid var(--line);border-radius:13px;padding:15px 17px;margin:10px 0;line-height:1.7;white-space:pre-wrap;word-break:break-word}
.answer img,.material-preview img{max-width:100%;border-radius:13px}
.material-preview{margin-top:14px}.material-preview video,.material-preview iframe{width:100%;aspect-ratio:16/9;border:0;border-radius:14px;background:#0b1526}
.builder-row{border:1.5px solid var(--line);border-radius:16px;padding:20px;margin:16px 0;background:var(--surface2)}
.builder-head{display:flex;gap:9px;align-items:center}.builder-head b{flex:1;color:var(--navy)}
.progress{height:12px;background:#e3ebf4;border-radius:999px;overflow:hidden}.progress i{display:block;height:100%;background:linear-gradient(90deg,var(--brand),#2dd4bf);border-radius:999px;transition:width .4s}
.answers-grid{display:grid;grid-template-columns:1fr 1fr;gap:18px;align-items:start}
.answer-card{background:#fff;border:1px solid var(--line);border-radius:var(--radius);box-shadow:var(--shadow);padding:24px}
.answer-card h3{margin:0;font-size:19px;color:var(--navy)}
.join-panel{background:linear-gradient(120deg,var(--navy),var(--navy2) 60%,#0f6a5c);color:#fff;border-radius:22px;padding:30px 32px;margin-bottom:24px;box-shadow:var(--shadow)}
.join-panel h3{color:#fff;margin:0 0 6px;font-size:22px}.join-panel p{color:#cfdff0;margin:0 0 18px}
.join-form{display:flex;gap:12px;flex-wrap:wrap}.join-form input{max-width:300px;font-size:19px;font-weight:800;letter-spacing:.14em;text-transform:uppercase;text-align:center;border:none}
.join-form .btn{background:#fff;color:var(--navy);padding:13px 26px}.join-form .btn:hover{background:#eaf6f2;color:var(--navy)}
.card-strip{height:7px;border-radius:99px;background:linear-gradient(90deg,var(--brand),#2dd4bf,var(--blue));margin:-24px -24px 18px;border-radius:18px 18px 0 0}
.crumb{color:var(--muted);font-weight:650;font-size:14px;margin:0 0 14px}.crumb a:hover{color:var(--brand-dark)}
.steps{display:grid;grid-template-columns:repeat(4,1fr);gap:18px;margin-top:8px}
.step{background:#fff;border:1px solid var(--line);border-radius:var(--radius);padding:24px;box-shadow:var(--shadow)}
.step b.num{display:grid;place-items:center;width:34px;height:34px;border-radius:11px;background:var(--navy);color:#fff;margin-bottom:14px}
.step h3{margin:0 0 7px;color:var(--navy);font-size:18px}
footer{padding:36px 0;color:var(--muted);border-top:1px solid var(--line);margin-top:20px;background:#fff;font-size:14px}
.footer-in{display:flex;gap:16px;flex-wrap:wrap;align-items:center;justify-content:space-between}
.sticky-submit{position:sticky;bottom:14px;z-index:20;box-shadow:0 14px 34px rgba(14,124,107,.35)}
@media(max-width:960px){.grid{grid-template-columns:1fr 1fr}.steps{grid-template-columns:1fr 1fr}.hero-grid{grid-template-columns:1fr}.mock{transform:none;max-width:520px}
.auth-wrap{grid-template-columns:1fr}.auth-side{padding:32px}.answers-grid{grid-template-columns:1fr}}
@media(max-width:640px){.wrap{padding:0 15px}.grid,.grid2,.formgrid{grid-template-columns:1fr}.stats{grid-template-columns:1fr 1fr}.steps{grid-template-columns:1fr}
.panel{padding:21px}.hero{padding:44px 0 50px}.navlinks{display:none}.account-link{display:none}.logo small{display:none}
.authbox{padding:32px 24px}.auth-wrap{margin:22px auto}.taskcard-body{padding:4px 20px 24px}.taskcard-head{padding:22px}
.choice{padding:18px 16px;font-size:17.5px}.btn.big{padding:18px}.join-form input{max-width:none;flex:1}
.lessonrow,.taskrow{flex-wrap:wrap}.page-band{padding:24px 22px}.sectionhead h2{font-size:26px}}
@media(prefers-reduced-motion:reduce){*{transition:none!important;animation:none!important}}
"""


def now_iso():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def db():
    DB_PATH.parent.mkdir(parents=True, exist_ok=True)
    UPLOAD_DIR.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(DB_PATH, timeout=10)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys=ON")
    conn.execute("PRAGMA journal_mode=WAL")
    return conn


def hash_password(password, salt=None):
    salt = salt or secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode(), bytes.fromhex(salt), 240_000).hex()
    return f"pbkdf2_sha256$240000${salt}${digest}"


def verify_password(password, stored):
    try:
        _, rounds, salt, digest = stored.split("$", 3)
        candidate = hashlib.pbkdf2_hmac("sha256", password.encode(), bytes.fromhex(salt), int(rounds)).hex()
        return hmac.compare_digest(candidate, digest)
    except Exception:
        return False


def invite_code():
    alphabet = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
    return "".join(secrets.choice(alphabet) for _ in range(6))


def init_db():
    conn = db()
    conn.executescript("""
        CREATE TABLE IF NOT EXISTS users(
            id INTEGER PRIMARY KEY AUTOINCREMENT, email TEXT NOT NULL UNIQUE COLLATE NOCASE,
            name TEXT NOT NULL, password_hash TEXT NOT NULL,
            role TEXT NOT NULL CHECK(role IN ('admin','teacher','student')),
            is_active INTEGER NOT NULL DEFAULT 1, created_at TEXT NOT NULL, last_login_at TEXT);
        CREATE TABLE IF NOT EXISTS sessions(
            token_hash TEXT PRIMARY KEY, user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
            expires_at TEXT NOT NULL, created_at TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS classrooms(
            id INTEGER PRIMARY KEY AUTOINCREMENT, teacher_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
            name TEXT NOT NULL, description TEXT NOT NULL DEFAULT '', invite_code TEXT NOT NULL UNIQUE,
            capacity INTEGER NOT NULL DEFAULT 20, is_open INTEGER NOT NULL DEFAULT 1,
            created_at TEXT NOT NULL, updated_at TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS classroom_members(
            classroom_id INTEGER NOT NULL REFERENCES classrooms(id) ON DELETE CASCADE,
            student_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
            status TEXT NOT NULL DEFAULT 'active' CHECK(status IN ('active','left','kicked')),
            joined_at TEXT NOT NULL, updated_at TEXT NOT NULL,
            PRIMARY KEY(classroom_id, student_id));
        CREATE TABLE IF NOT EXISTS lessons(
            id INTEGER PRIMARY KEY AUTOINCREMENT, classroom_id INTEGER NOT NULL REFERENCES classrooms(id) ON DELETE CASCADE,
            title TEXT NOT NULL, description TEXT NOT NULL DEFAULT '', sort_order INTEGER NOT NULL DEFAULT 0,
            created_at TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS files(
            id INTEGER PRIMARY KEY AUTOINCREMENT, owner_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
            original_name TEXT NOT NULL, stored_name TEXT NOT NULL UNIQUE, mime_type TEXT NOT NULL,
            size_bytes INTEGER NOT NULL, purpose TEXT NOT NULL, created_at TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS materials(
            id INTEGER PRIMARY KEY AUTOINCREMENT, lesson_id INTEGER NOT NULL REFERENCES lessons(id) ON DELETE CASCADE,
            title TEXT NOT NULL, kind TEXT NOT NULL, file_id INTEGER REFERENCES files(id) ON DELETE SET NULL,
            external_url TEXT NOT NULL DEFAULT '', created_at TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS task_cards(
            id INTEGER PRIMARY KEY AUTOINCREMENT, teacher_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
            title TEXT NOT NULL, description TEXT NOT NULL DEFAULT '', components_json TEXT NOT NULL,
            created_at TEXT NOT NULL, updated_at TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS card_assignments(
            id INTEGER PRIMARY KEY AUTOINCREMENT, card_id INTEGER REFERENCES task_cards(id) ON DELETE SET NULL,
            lesson_id INTEGER NOT NULL REFERENCES lessons(id) ON DELETE CASCADE,
            classroom_id INTEGER NOT NULL REFERENCES classrooms(id) ON DELETE CASCADE,
            teacher_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
            title TEXT NOT NULL, description TEXT NOT NULL DEFAULT '', components_json TEXT NOT NULL,
            status TEXT NOT NULL DEFAULT 'collecting' CHECK(status IN ('collecting','published')),
            sent_at TEXT NOT NULL, published_at TEXT);
        CREATE TABLE IF NOT EXISTS card_responses(
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            assignment_id INTEGER NOT NULL REFERENCES card_assignments(id) ON DELETE CASCADE,
            student_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
            answers_json TEXT NOT NULL, created_at TEXT NOT NULL, updated_at TEXT NOT NULL,
            UNIQUE(assignment_id, student_id));
        CREATE INDEX IF NOT EXISTS idx_members_student ON classroom_members(student_id,status);
        CREATE INDEX IF NOT EXISTS idx_lessons_classroom ON lessons(classroom_id,sort_order,id);
        CREATE INDEX IF NOT EXISTS idx_assignments_lesson ON card_assignments(lesson_id,id DESC);
        CREATE INDEX IF NOT EXISTS idx_responses_assignment ON card_responses(assignment_id);
    """)
    admin_email = (os.environ.get("CLASSROOM_ADMIN_EMAIL") or os.environ.get("COURSE_ADMIN_EMAIL", "")).strip().lower()
    admin_password = os.environ.get("CLASSROOM_ADMIN_PASSWORD") or os.environ.get("COURSE_ADMIN_PASSWORD", "")
    admin_name = os.environ.get("CLASSROOM_ADMIN_NAME") or os.environ.get("COURSE_ADMIN_NAME", "管理员")
    if admin_email and admin_password and not conn.execute(
            "SELECT id FROM users WHERE email=?", (admin_email,)).fetchone():
        conn.execute(
            "INSERT INTO users(email,name,password_hash,role,is_active,created_at) VALUES(?,?,?,'admin',1,?)",
            (admin_email, admin_name, hash_password(admin_password), now_iso()))
    conn.commit()
    conn.close()


def esc(value):
    return html.escape("" if value is None else str(value), quote=True)

ICONS = {
    "classroom": '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M3 21h18M5 21V8l7-5 7 5v13"/><path d="M9 21v-6h6v6"/></svg>',
    "book": '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M4 19.5A2.5 2.5 0 0 1 6.5 17H20V4H6.5A2.5 2.5 0 0 0 4 6.5z"/><path d="M4 19.5A2.5 2.5 0 0 0 6.5 22H20v-5"/></svg>',
    "card": '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="5" width="18" height="14" rx="3"/><path d="M3 10h18M7 15h5"/></svg>',
    "users": '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><circle cx="9" cy="8" r="3.5"/><path d="M2.5 20c.8-3.2 3.4-5 6.5-5s5.7 1.8 6.5 5M16 5.2a3.5 3.5 0 0 1 0 5.9M18.5 15.4c1.6.7 2.7 2.2 3 4.6"/></svg>',
    "play": '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="5" width="18" height="14" rx="3"/><path d="m10 9 5 3-5 3z"/></svg>',
    "spark": '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M12 3l1.9 5.6L19.5 10l-5.6 1.9L12 17.5l-1.9-5.6L4.5 10l5.6-1.4zM19 16l.8 2.2L22 19l-2.2.8L19 22l-.8-2.2L16 19l2.2-.8z"/></svg>',
    "logo": '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round"><path d="M4 5.5A2.5 2.5 0 0 1 6.5 3H20v15H6.5A2.5 2.5 0 0 0 4 20.5z"/><path d="M4 18V5.5M8.5 8h7M8.5 12h4.5"/></svg>',
}

def icon(name, cls="feature-ico"):
    return f'<div class="{cls}">{ICONS[name]}</div>'


def parse_multipart(body, content_type):
    match = re.search(r"boundary=(?:\"([^\"]+)\"|([^;]+))", content_type or "")
    if not match:
        raise ValueError("上传格式不正确")
    boundary = (match.group(1) or match.group(2)).strip().encode()
    fields, files = {}, {}
    for part in body.split(b"--" + boundary):
        if part in (b"", b"--", b"--\r\n", b"\r\n"):
            continue
        if part.startswith(b"\r\n"):
            part = part[2:]
        if part.endswith(b"\r\n"):
            part = part[:-2]
        if part.endswith(b"--"):
            part = part[:-2].rstrip(b"\r\n")
        header_blob, sep, data = part.partition(b"\r\n\r\n")
        if not sep:
            continue
        headers = header_blob.decode("utf-8", "replace")
        name_match = re.search(r'name="([^"]+)"', headers)
        if not name_match:
            continue
        name = name_match.group(1)
        filename_match = re.search(r'filename="([^"]*)"', headers)
        if filename_match is not None:
            filename = unquote(filename_match.group(1)).strip()
            if filename:
                type_match = re.search(r"Content-Type:\s*([^\r\n]+)", headers, re.I)
                files[name] = {
                    "filename": Path(filename).name,
                    "content_type": type_match.group(1).strip() if type_match else "application/octet-stream",
                    "data": data,
                }
        else:
            fields.setdefault(name, []).append(data.decode("utf-8", "replace"))
    return fields, files


def save_upload(conn, owner_id, upload, purpose, max_size, allowed_exts=None):
    data = upload["data"]
    if len(data) > max_size:
        raise ValueError(f"文件太大，最大 {max_size // 1024 // 1024}MB")
    ext = Path(upload["filename"]).suffix.lower()
    if allowed_exts is not None and ext not in allowed_exts:
        raise ValueError("不支持这个文件类型")
    stored = secrets.token_hex(18) + ext
    UPLOAD_DIR.mkdir(parents=True, exist_ok=True)
    (UPLOAD_DIR / stored).write_bytes(data)
    mime = upload.get("content_type") or mimetypes.guess_type(upload["filename"])[0] or "application/octet-stream"
    cur = conn.execute(
        """INSERT INTO files(owner_id,original_name,stored_name,mime_type,size_bytes,purpose,created_at)
           VALUES(?,?,?,?,?,?,?)""",
        (owner_id, upload["filename"], stored, mime, len(data), purpose, now_iso()))
    return cur.lastrowid


def sanitize_components(raw):
    try:
        items = json.loads(raw or "[]")
    except Exception:
        raise ValueError("任务卡组件格式不正确")
    if not isinstance(items, list) or not items:
        raise ValueError("任务卡至少添加一个组件")
    cleaned = []
    for idx, item in enumerate(items[:40]):
        ctype = str(item.get("type", "")).strip()
        if ctype not in COMPONENT_TYPES:
            continue
        label = str(item.get("label", "")).strip()[:300]
        if not label:
            raise ValueError("每个组件都要填写标题")
        options = [str(x).strip()[:120] for x in item.get("options", []) if str(x).strip()][:20]
        if ctype in ("single", "multiple") and len(options) < 2:
            raise ValueError(f"“{label}”至少填写两个选项，每行一个")
        cleaned.append({
            "id": f"c{idx+1}", "type": ctype, "label": label,
            "help": str(item.get("help", "")).strip()[:500],
            "required": bool(item.get("required")) and not ctype.startswith("display_"),
            "options": options,
            "placeholder": str(item.get("placeholder", "")).strip()[:160],
            "image_url": str(item.get("image_url", "")).strip()[:1000],
        })
    if not cleaned:
        raise ValueError("任务卡至少添加一个有效组件")
    return cleaned


class Handler(BaseHTTPRequestHandler):
    server_version = "ClassroomPlatform/1.0"

    def log_message(self, fmt, *args):
        print(f"{self.address_string()} - {fmt % args}", flush=True)

    def cookie_map(self):
        jar = cookies.SimpleCookie()
        try:
            jar.load(self.headers.get("Cookie", ""))
        except Exception:
            pass
        return {k: v.value for k, v in jar.items()}

    def csrf_token(self):
        token = self.cookie_map().get("csrf", "")
        if not re.fullmatch(r"[A-Za-z0-9_-]{32,}", token or ""):
            token = secrets.token_urlsafe(32)
            self._new_csrf = token
        return token

    def csrf_field(self):
        return f'<input type="hidden" name="csrf" value="{esc(self.csrf_token())}">'

    def check_csrf(self, form):
        supplied = form.get("csrf", [""])[0]
        expected = self.cookie_map().get("csrf", "")
        return bool(expected) and hmac.compare_digest(supplied, expected)

    def current_user(self, conn):
        token = self.cookie_map().get("session", "")
        if not token:
            return None
        return conn.execute(
            """SELECT u.* FROM sessions s JOIN users u ON u.id=s.user_id
               WHERE s.token_hash=? AND s.expires_at>? AND u.is_active=1""",
            (hashlib.sha256(token.encode()).hexdigest(), now_iso())).fetchone()

    def send_bytes(self, body, status=200, content_type="text/html; charset=utf-8", headers=None):
        if isinstance(body, str):
            body = body.encode()
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "same-origin")
        self.send_header("X-Frame-Options", "SAMEORIGIN")
        if getattr(self, "_new_csrf", None):
            secure = "; Secure" if COOKIE_SECURE else ""
            self.send_header("Set-Cookie", f"csrf={self._new_csrf}; Path=/; Max-Age=2592000; SameSite=Lax{secure}")
        for key, value in (headers or []):
            self.send_header(key, value)
        self.end_headers()
        self.wfile.write(body)

    def redirect(self, location, headers=None):
        self.send_bytes("", 303, headers=[("Location", location)] + (headers or []))

    def layout(self, title, body, user=None, message="", error=""):
        alerts = ""
        if message:
            alerts += f'<div class="alert ok" role="status"><span class="a-ico">✓</span><span>{esc(message)}</span></div>'
        if error:
            alerts += f'<div class="alert err" role="alert"><span class="a-ico">!</span><span>{esc(error)}</span></div>'
        if user:
            role_name = {"admin": "管理员", "teacher": "老师", "student": "学生"}[user["role"]]
            if user["role"] == "admin":
                links = '<a href="/admin">管理后台</a>'
            elif user["role"] == "teacher":
                links = '<a href="/teacher">我的教室</a><a href="/teacher/cards">我的任务卡</a>'
            else:
                links = '<a href="/student">我的教室</a>'
            account = f"""<nav class="navlinks">{links}</nav><div class="spacer"></div>
              <a class="user-chip" href="/account"><span class="avatar">{esc(user['name'][:1])}</span>
              <span class="account-link" style="padding-left:0">{esc(user['name'])} · {role_name}</span></a>
              <form method="post" action="/logout" style="display:inline">{self.csrf_field()}
              <button class="btn secondary small" type="submit">退出</button></form>"""
        else:
            account = '<div class="spacer"></div><a class="account-link" href="/login">登录</a><a class="btn small" href="/register">学生注册</a>'
        return f"""<!doctype html><html lang="zh-CN"><head><meta charset="utf-8">
        <meta name="viewport" content="width=device-width,initial-scale=1">
        <title>{esc(title)} · {esc(SITE_NAME)}</title><link rel="stylesheet" href="/static/app.css?v=0.2.0">
        <meta name="description" content="老师发卡，学生快速回答，老师公布完整问答的课堂互动平台"></head>
        <body><header><div class="wrap nav"><a class="logo" href="/">
        <span class="logo-mark">{ICONS['logo']}</span><span>{esc(SITE_NAME)}<small>INTERACTIVE CLASSROOM</small></span></a>
        {account}</div></header>
        <main>{alerts and f'<div class="wrap">{alerts}</div>'}{body}</main>
        <footer><div class="wrap footer-in"><span>{esc(SITE_NAME)} · 老师发卡，学生快速回答，老师公布完整问答</span>
        <span>v{APP_VERSION}</span></div></footer>
        <script>
        document.addEventListener('submit',function(e){{
          var b=e.target.querySelector('button[type=submit]');
          if(b&&!b.disabled){{b.disabled=true;b.dataset.label=b.innerHTML;
            b.innerHTML='<span class="spin"></span>处理中…';
            setTimeout(function(){{b.disabled=false;b.innerHTML=b.dataset.label;}},12000);}}
        }});
        </script></body></html>"""

    def not_found(self, user):
        body = f'<div class="wrap section"><div class="panel empty">{icon("spark","empty-ico")}<b>页面不存在或无权访问</b>链接可能已失效，或当前账号没有这个权限。<br><br><a class="btn" href="/">返回首页</a></div></div>'
        return self.send_bytes(self.layout("页面不存在", body, user), 404)

    def require_role(self, user, roles, next_url="/"):
        if not user:
            self.redirect("/login?next=" + quote(next_url, safe="/"))
            return False
        if user["role"] not in roles:
            self.send_bytes(self.layout("无权限", '<div class="wrap section"><div class="panel empty">当前账号没有这个权限。</div></div>', user), 403)
            return False
        return True

    def classroom_access(self, conn, user, classroom_id):
        classroom = conn.execute(
            """SELECT c.*,u.name AS teacher_name FROM classrooms c JOIN users u ON u.id=c.teacher_id
               WHERE c.id=?""", (classroom_id,)).fetchone()
        if not classroom or not user:
            return classroom, None
        if user["role"] == "admin":
            return classroom, "admin"
        if user["role"] == "teacher" and classroom["teacher_id"] == user["id"]:
            return classroom, "teacher"
        if user["role"] == "student":
            member = conn.execute(
                "SELECT status FROM classroom_members WHERE classroom_id=? AND student_id=?",
                (classroom_id, user["id"])).fetchone()
            if member and member["status"] == "active":
                return classroom, "student"
        return classroom, None

    def member_count(self, conn, classroom_id):
        return conn.execute(
            "SELECT COUNT(*) FROM classroom_members WHERE classroom_id=? AND status='active'",
            (classroom_id,)).fetchone()[0]

    def home(self, conn, user, query):
        if user:
            target = {"admin": "/admin", "teacher": "/teacher", "student": "/student"}[user["role"]]
            role_hint = {"admin": "创建老师账号，查看平台整体情况。",
                         "teacher": "进入教室、加载教材、发任务卡给全班。",
                         "student": "进入教室，看教材，回答老师的任务卡。"}[user["role"]]
            body = f"""<section class="hero"><div class="wrap hero-grid"><div>
              <span class="eyebrow">课堂互动平台</span>
              <h1>欢迎回来，<em>{esc(user['name'])}</em></h1>
              <p>{role_hint}</p>
              <div class="actions"><a class="btn" href="{target}">进入工作台 →</a></div></div>
              <div class="mock"><div class="mock-head"><h3>课中快速反馈</h3><span class="badge warn"><span class="dot"></span>收集回答中</span></div>
              <p class="q">你理解了吗？</p><div class="mock-opt on">理解了</div><div class="mock-opt">还有疑问</div>
              <div class="mock-bar"><i></i></div><span class="hint">已有同学回答，老师公布后全班看完整问答</span></div>
              </div></section>"""
        else:
            body = f"""<section class="hero"><div class="wrap hero-grid"><div>
              <span class="eyebrow">课堂互动 · 加快教学节奏</span>
              <h1>老师发卡，学生<em>快速回答</em>。</h1>
              <p>老师创建教室、加载教材、制作专属任务卡；学生凭邀请码加入，课堂上快速填写，老师实时查看，再公布完整问题和每个人的回答。</p>
              <div class="actions"><a class="btn" href="/register">学生注册</a>
              <a class="btn secondary" href="/login">老师 / 管理员登录</a></div>
              <div class="hero-points"><span><i></i>不限时</span><span><i></i>不评分</span><span><i></i>不排名</span><span><i></i>公布完整问答</span></div></div>
              <div class="mock"><div class="mock-head"><h3>课中快速反馈</h3><span class="badge warn"><span class="dot"></span>收集回答中</span></div>
              <p class="q">你理解了吗？</p><div class="mock-opt on">理解了</div><div class="mock-opt">还有疑问</div>
              <div class="mock-bar"><i></i></div><span class="hint">公布前只看自己的回答，公布后全班看完整问答</span></div>
              </div></section>
              <section class="section"><div class="wrap">
              <div class="sectionhead"><div><h2>一堂课，四步走完</h2><p class="sub">备课、发卡、回答、公布，全部在一个平台完成。</p></div></div>
              <div class="steps">
              <div class="step"><b class="num">1</b><h3>开教室</h3><p class="muted">老师创建教室，学生凭邀请码加入，每间教室最多 20 人。</p></div>
              <div class="step"><b class="num">2</b><h3>加载教材</h3><p class="muted">PDF、PPT、图片、视频按堂课分享，上传或链接都可以。</p></div>
              <div class="step"><b class="num">3</b><h3>发任务卡</h3><p class="muted">老师用自己的任务卡库一键发给全班，学生大按钮快速回答。</p></div>
              <div class="step"><b class="num">4</b><h3>公布问答</h3><p class="muted">老师实时看全班回答，公布后全班看完整问题和每个人的回答。</p></div>
              </div>
              <div class="grid" style="margin-top:22px">
              <div class="card">{icon("classroom")}<h3>教室与课堂分开管理</h3><p class="muted">一个教室多堂课，教材和任务卡按堂课组织，不串课。</p></div>
              <div class="card">{icon("card","feature-ico blue")}<h3>老师专属任务卡库</h3><p class="muted">单选、多选、判断、文字、拍照上传，老师自己组合组件。</p></div>
              <div class="card">{icon("users","feature-ico amber")}<h3>只收集互动信息</h3><p class="muted">不限时、不评分、不核对正确答案，只为加快课堂节奏。</p></div>
              </div></div></section>"""
        return self.layout("首页", body, user, query.get("msg", [""])[0])

    def auth_page(self, mode, user, query, error=""):
        is_register = mode == "register"
        next_url = query.get("next", ["/"])[0]
        if not next_url.startswith("/") or next_url.startswith("//"):
            next_url = "/"
        name_field = '<label>姓名</label><input name="name" required maxlength="50" autocomplete="name" placeholder="你的姓名">' if is_register else ""
        side = f"""<div class="auth-side"><span class="eyebrow">{esc(SITE_NAME)}</span>
          <h2>让每一次课堂互动<br>都快一步。</h2>
          <p>老师发卡，学生快速回答，老师公布完整问答。</p>
          <ul><li><i>✓</i>邀请码加入教室，最多 20 人</li>
          <li><i>✓</i>教材按堂课分享，任务卡一键发放</li>
          <li><i>✓</i>不限时、不评分，只收集互动信息</li></ul></div>"""
        body = f"""<div class="wrap"><div class="auth-wrap">{side}<div class="authbox">
          <h1>{'学生注册' if is_register else '欢迎回来'}</h1>
          <p class="hint" style="font-size:14.5px">{'注册后输入老师给的邀请码加入教室。老师账号由管理员开通。' if is_register else '学生、老师和管理员都从这里登录。'}</p>
          <form method="post" action="/{mode}">{self.csrf_field()}<input type="hidden" name="next" value="{esc(next_url)}">
          {name_field}<label>{'邮箱' if is_register else '账号 / 邮箱'}</label>
          <input name="email" type="{'email' if is_register else 'text'}" required autocomplete="username" placeholder="{'you@example.com' if is_register else '请输入账号'}">
          <label>密码</label><input name="password" type="password" required minlength="8" autocomplete="{'new-password' if is_register else 'current-password'}" placeholder="至少 8 位">
          <button class="btn big" style="margin-top:24px" type="submit">{'注册并加入教室' if is_register else '登录'}</button></form>
          <p class="hint" style="margin-top:20px;text-align:center">{'已有账号？<a href="/login" style="color:var(--brand-dark);font-weight:700">去登录</a>' if is_register else '学生还没有账号？<a href="/register" style="color:var(--brand-dark);font-weight:700">去注册</a>'}</p>
          </div></div></div>"""
        return self.layout("学生注册" if is_register else "登录", body, user, error=error)

    def account_page(self, user, query, error=""):
        role = {"admin": "管理员", "teacher": "老师", "student": "学生"}[user["role"]]
        body = f"""<div class="wrap"><div class="panel authbox center"><h1>账号设置</h1>
          <p><b>{esc(user['name'])}</b><br><span class="hint">{esc(user['email'])} · {role}</span></p>
          <form method="post" action="/account/password">{self.csrf_field()}
          <label>当前密码</label><input name="current_password" type="password" required autocomplete="current-password">
          <label>新密码</label><input name="new_password" type="password" required minlength="8" autocomplete="new-password">
          <button class="btn" style="margin-top:20px" type="submit">修改密码</button></form></div></div>"""
        return self.layout("账号设置", body, user, query.get("msg", [""])[0], error)

    def admin_page(self, conn, user, query):
        counts = [
            ("老师", conn.execute("SELECT COUNT(*) FROM users WHERE role='teacher'").fetchone()[0]),
            ("学生", conn.execute("SELECT COUNT(*) FROM users WHERE role='student'").fetchone()[0]),
            ("教室", conn.execute("SELECT COUNT(*) FROM classrooms").fetchone()[0]),
            ("已发任务卡", conn.execute("SELECT COUNT(*) FROM card_assignments").fetchone()[0]),
        ]
        stats = "".join(f'<div class="stat"><b>{v}</b><span>{k}</span></div>' for k, v in counts)
        users = conn.execute("SELECT * FROM users ORDER BY role,id DESC").fetchall()
        rows = ""
        for item in users:
            role = {"admin": "管理员", "teacher": "老师", "student": "学生"}[item["role"]]
            status = "正常" if item["is_active"] else "已停用"
            actions = ""
            if item["id"] != user["id"] and item["role"] != "admin":
                actions += f"""<form method="post" action="/admin/users/{item['id']}/toggle">{self.csrf_field()}
                  <button class="btn {'danger' if item['is_active'] else ''} small" type="submit">{'停用' if item['is_active'] else '启用'}</button></form>"""
            if item["role"] == "teacher":
                actions += f"""<form method="post" action="/admin/users/{item['id']}/reset-password" class="actions">{self.csrf_field()}
                  <input name="password" type="password" minlength="8" placeholder="新密码" style="width:130px;padding:7px 10px">
                  <button class="btn secondary small" type="submit">重置</button></form>"""
            rows += f"""<tr><td><b>{esc(item['name'])}</b><br><span class="hint">{esc(item['email'])}</span></td>
              <td>{role}</td><td>{status}</td><td>{esc(item['created_at'][:10])}</td>
              <td><div class="actions">{actions}</div></td></tr>"""
        body = f"""<section class="section"><div class="wrap">
          <div class="page-band"><span class="badge">管理员</span><h2>管理后台</h2><p>创建老师账号，查看平台整体情况。老师不能自己注册。</p></div><div class="stats">{stats}</div>
          <div class="grid2" style="margin-top:22px;align-items:start">
          <div class="panel"><h3 style="margin-top:0">创建老师账号</h3>
          <form method="post" action="/admin/teachers">{self.csrf_field()}
          <label>老师姓名</label><input name="name" required maxlength="50">
          <label>登录邮箱</label><input name="email" type="email" required>
          <label>初始密码</label><input name="password" type="password" required minlength="8">
          <button class="btn" style="margin-top:20px" type="submit">创建老师</button></form></div>
          <div class="panel"><h3 style="margin-top:0">说明</h3><p class="muted" style="line-height:1.75">
          老师不能自己注册。创建后把邮箱和初始密码交给老师，老师登录后可自行修改密码、创建教室和任务卡。</p></div></div>
          <div class="panel" style="margin-top:22px"><h3 style="margin-top:0">全部账号</h3>
          <div class="table-scroll"><table><tr><th>用户</th><th>角色</th><th>状态</th><th>创建日期</th><th>操作</th></tr>{rows}</table></div></div>
          </div></section>"""
        return self.layout("管理后台", body, user, query.get("msg", [""])[0])

    def teacher_home(self, conn, user, query):
        classrooms = conn.execute(
            "SELECT * FROM classrooms WHERE teacher_id=? ORDER BY id DESC", (user["id"],)).fetchall()
        cards = ""
        total_students = total_lessons = 0
        for room in classrooms:
            count = self.member_count(conn, room["id"])
            lessons = conn.execute("SELECT COUNT(*) FROM lessons WHERE classroom_id=?", (room["id"],)).fetchone()[0]
            total_students += count; total_lessons += lessons
            cards += f"""<article class="card"><div class="card-strip"></div>
              <span class="badge{'' if room['is_open'] else ' gray'}"><span class="dot"></span>{'开放加入' if room['is_open'] else '已关闭加入'}</span>
              <h3 style="margin-top:14px"><a href="/classroom/{room['id']}">{esc(room['name'])}</a></h3>
              <p class="muted">{esc(room['description'] or '暂无介绍')}</p>
              <div class="meta"><span>邀请码 {esc(room['invite_code'])}</span><span>{count}/20 人</span><span>{lessons} 堂课</span></div>
              <div class="actions" style="margin-top:20px"><a class="btn small" href="/classroom/{room['id']}">进入教室 →</a></div></article>"""
        card_count = conn.execute(
            "SELECT COUNT(*) FROM task_cards WHERE teacher_id=?", (user["id"],)).fetchone()[0]
        body = f"""<section class="section"><div class="wrap">
          <div class="page-band"><span class="badge">老师工作台</span>
          <h2>我的教室</h2><p>教室、课堂、教材、任务卡都在这里管理。</p>
          <div class="actions" style="margin-top:20px">
          <a class="btn" href="/teacher/classrooms/new" style="background:#fff;color:var(--navy)">＋ 创建教室</a>
          <a class="btn secondary" href="/teacher/cards">我的任务卡（{card_count}）</a></div></div>
          <div class="stats" style="margin-bottom:24px">
          <div class="stat"><b>{len(classrooms)}</b><span>教室</span></div>
          <div class="stat"><b>{total_students}</b><span>在读学生</span></div>
          <div class="stat"><b>{total_lessons}</b><span>堂课</span></div>
          <div class="stat"><b>{card_count}</b><span>任务卡</span></div></div>
          {f'<div class="grid">{cards}</div>' if cards else f'<div class="panel empty">{icon("classroom","empty-ico")}<b>还没有教室</b>先创建一个教室，再把邀请码发给学生加入。<br><br><a class="btn" href="/teacher/classrooms/new">＋ 创建第一个教室</a></div>'}
          </div></section>"""
        return self.layout("我的教室", body, user, query.get("msg", [""])[0])

    def classroom_form(self, user, query, room=None):
        title = "教室设置" if room else "创建教室"
        action = f"/classroom/{room['id']}/settings" if room else "/teacher/classrooms/new"
        name = room["name"] if room else ""
        desc = room["description"] if room else ""
        is_open = room["is_open"] if room else 1
        body = f"""<div class="wrap section"><div class="panel authbox center"><h1>{title}</h1>
          <form method="post" action="{action}">{self.csrf_field()}
          <label>教室名称</label><input name="name" required maxlength="80" value="{esc(name)}" placeholder="例如：周六阅读班">
          <label>教室介绍</label><textarea name="description" placeholder="给学生看的简单介绍">{esc(desc)}</textarea>
          <label class="check"><input type="checkbox" name="is_open" value="1" {'checked' if is_open else ''}> 开放学生凭邀请码加入</label>
          <p class="hint">每间教室最多 20 名学生。</p>
          <button class="btn big" style="margin-top:20px" type="submit">保存教室</button></form></div></div>"""
        return self.layout(title, body, user, query.get("msg", [""])[0])

    def student_home(self, conn, user, query):
        rooms = conn.execute(
            """SELECT c.*,u.name AS teacher_name FROM classroom_members m
               JOIN classrooms c ON c.id=m.classroom_id JOIN users u ON u.id=c.teacher_id
               WHERE m.student_id=? AND m.status='active' ORDER BY m.joined_at DESC""",
            (user["id"],)).fetchall()
        cards = ""
        for room in rooms:
            count = self.member_count(conn, room["id"])
            lessons = conn.execute("SELECT COUNT(*) FROM lessons WHERE classroom_id=?", (room["id"],)).fetchone()[0]
            cards += f"""<article class="card"><div class="card-strip"></div>
              <span class="badge blue">{esc(room['teacher_name'])} 老师</span>
              <h3 style="margin-top:14px"><a href="/classroom/{room['id']}">{esc(room['name'])}</a></h3>
              <p class="muted">{esc(room['description'] or '暂无介绍')}</p>
              <div class="meta"><span>{count}/20 人</span><span>{lessons} 堂课</span></div>
              <div class="actions" style="margin-top:20px"><a class="btn" href="/classroom/{room['id']}">进入教室 →</a></div></article>"""
        body = f"""<section class="section"><div class="wrap">
          <div class="join-panel"><h3>输入邀请码加入教室</h3>
          <p>邀请码由老师提供，加入后就能看教材、回答任务卡。</p>
          <form method="post" action="/student/join" class="join-form">{self.csrf_field()}
          <input name="invite_code" required maxlength="12" placeholder="ABC123" autocomplete="off">
          <button class="btn" type="submit">加入教室</button></form></div>
          <div class="sectionhead"><div><h2>我的教室</h2><p class="sub">点进教室，选择今天的课堂。</p></div></div>
          {f'<div class="grid">{cards}</div>' if cards else f'<div class="panel empty">{icon("users","empty-ico")}<b>还没有加入教室</b>在上方输入老师给的邀请码即可加入。</div>'}
          </div></section>"""
        return self.layout("我的教室", body, user, query.get("msg", [""])[0])

    def classroom_page(self, conn, user, classroom_id, query):
        room, access = self.classroom_access(conn, user, classroom_id)
        if not room or not access:
            return None
        lessons = conn.execute(
            "SELECT * FROM lessons WHERE classroom_id=? ORDER BY sort_order,id", (classroom_id,)).fetchall()
        count = self.member_count(conn, classroom_id)
        lesson_rows = ""
        for lesson in lessons:
            materials = conn.execute("SELECT COUNT(*) FROM materials WHERE lesson_id=?", (lesson["id"],)).fetchone()[0]
            tasks = conn.execute("SELECT COUNT(*) FROM card_assignments WHERE lesson_id=?", (lesson["id"],)).fetchone()[0]
            live = conn.execute(
                "SELECT COUNT(*) FROM card_assignments WHERE lesson_id=? AND status='collecting'",
                (lesson["id"],)).fetchone()[0]
            lesson_rows += f"""<div class="lessonrow">{icon("book","row-ico")}<div class="grow"><a href="/lesson/{lesson['id']}"><b>{esc(lesson['title'])}</b></a>
              <div class="hint">{esc(lesson['description'])} · {materials} 份教材 · {tasks} 张任务卡</div></div>
              {f'<span class="badge warn">{live} 张进行中</span>' if live else ''}
              <a class="btn secondary small" href="/lesson/{lesson['id']}">进入课堂</a></div>"""
        teacher_tools = ""
        if access == "teacher":
            members = conn.execute(
                """SELECT u.*,m.joined_at FROM classroom_members m JOIN users u ON u.id=m.student_id
                   WHERE m.classroom_id=? AND m.status='active' ORDER BY m.joined_at""",
                (classroom_id,)).fetchall()
            member_rows = "".join(
                f"""<tr><td><b>{esc(m['name'])}</b><br><span class="hint">{esc(m['email'])}</span></td>
                <td>{esc(m['joined_at'][:16].replace('T',' '))}</td>
                <td><form method="post" action="/classroom/{classroom_id}/members/{m['id']}/kick"
                onsubmit="return confirm('确定把这名学生踢出教室吗？')">{self.csrf_field()}
                <button class="btn danger small" type="submit">踢出</button></form></td></tr>"""
                for m in members) or '<tr><td colspan="3" class="hint">暂无学生加入</td></tr>'
            teacher_tools = f"""<div class="grid2" style="margin-top:22px;align-items:start">
              <div class="panel"><h3 style="margin-top:0">邀请学生</h3><div class="invite">{esc(room['invite_code'])}</div>
              <p class="hint">学生注册后输入邀请码加入。当前 {count}/20 人，{'开放加入' if room['is_open'] else '已关闭加入'}。</p>
              <div class="actions" style="margin-bottom:14px"><button class="btn secondary small" type="button"
              onclick="navigator.clipboard&&navigator.clipboard.writeText('{esc(room['invite_code'])}');this.textContent='已复制 ✓'">复制邀请码</button></div>
              <div class="actions"><a class="btn secondary small" href="/classroom/{classroom_id}/settings">教室设置</a>
              <form method="post" action="/classroom/{classroom_id}/reset-invite" onsubmit="return confirm('重置后旧邀请码立即失效，确定吗？')">{self.csrf_field()}
              <button class="btn secondary small" type="submit">重置邀请码</button></form></div>
              <h3>创建一堂课</h3><form method="post" action="/classroom/{classroom_id}/lessons">{self.csrf_field()}
              <label>课堂名称</label><input name="title" required placeholder="例如：第 1 课 认识人物">
              <label>课堂说明</label><textarea name="description"></textarea>
              <label>排序</label><input name="sort_order" type="number" value="{len(lessons)+1}">
              <button class="btn" style="margin-top:18px" type="submit">创建课堂</button></form></div>
              <div class="panel"><h3 style="margin-top:0">学生名单（{count}/20）</h3>
              <table><tr><th>学生</th><th>加入时间</th><th>操作</th></tr>{member_rows}</table></div></div>"""
        student_tools = ""
        if access == "student":
            student_tools = f"""<form method="post" action="/classroom/{classroom_id}/leave" style="margin-top:20px"
              onsubmit="return confirm('确定退出这个教室吗？')">{self.csrf_field()}
              <button class="btn danger small" type="submit">退出教室</button></form>"""
        body = f"""<section class="section"><div class="wrap" id="classroom-page" data-classroom-id="{classroom_id}">
          <p class="crumb"><a href="{'/teacher' if access=='teacher' else '/student' if access=='student' else '/admin'}">← 返回我的教室</a></p>
          <div class="page-band"><span class="badge">{esc(room['teacher_name'])} 老师 · {count}/20 人</span>
          <h2>{esc(room['name'])}</h2><p>{esc(room['description'] or '选择一堂课进入，查看教材和任务卡。')}</p></div>
          <div id="live-banner"></div>
          <div class="panel"><h3 style="margin-top:0">课堂列表</h3>
          {lesson_rows or f'<div class="empty">{icon("book","empty-ico")}<b>还没有课堂</b>{"在下方创建第一堂课，再加载教材、发任务卡。" if access=="teacher" else "老师创建课堂后会显示在这里。"}</div>'}</div>
          {teacher_tools}{student_tools}</div></section>
          <script>
          let latestKey='';
          async function pollLatest(){{
            try{{const r=await fetch('/api/classroom/{classroom_id}/latest'); if(!r.ok)return;
            const d=await r.json(); const key=d.assignment_id+':'+d.status;
            if(latestKey && key!==latestKey) location.reload(); latestKey=key;
            if(d.assignment_id && d.status==='collecting'){{
              document.getElementById('live-banner').innerHTML='<div class="alert ok"><span class="a-ico">✓</span><span>有进行中的任务卡：<a href="/assignment/'+d.assignment_id+'"><b>'+d.title+'</b></a>，点开快速回答。</span></div>';
            }}}}catch(e){{}}
          }}
          pollLatest(); setInterval(pollLatest,4000);
          </script>"""
        return self.layout(room["name"], body, user, query.get("msg", [""])[0])

    def material_preview(self, material):
        kind, url = material["kind"], material["external_url"]
        if material["file_id"]:
            url = f"/files/{material['file_id']}"
        if kind == "image":
            return f'<div class="material-preview"><img src="{esc(url)}" alt="{esc(material["title"])}"></div>'
        if kind == "video":
            if re.search(r"\.(mp4|webm|mov|m4v)(\?|$)", url, re.I) or material["file_id"]:
                return f'<div class="material-preview"><video controls playsinline preload="metadata" src="{esc(url)}"></video></div>'
            return f'<div class="material-preview"><iframe src="{esc(url)}" allowfullscreen></iframe></div>'
        if kind == "pdf":
            return f'<div class="material-preview"><iframe src="{esc(url)}"></iframe></div>'
        return f'<a class="btn secondary small" href="{esc(url)}" target="_blank" rel="noopener">打开 / 下载教材</a>'

    def lesson_page(self, conn, user, lesson_id, query):
        lesson = conn.execute(
            """SELECT l.*,c.name AS classroom_name,c.teacher_id FROM lessons l
               JOIN classrooms c ON c.id=l.classroom_id WHERE l.id=?""", (lesson_id,)).fetchone()
        if not lesson:
            return None
        room, access = self.classroom_access(conn, user, lesson["classroom_id"])
        if not access:
            return None
        materials = conn.execute(
            "SELECT * FROM materials WHERE lesson_id=? ORDER BY id", (lesson_id,)).fetchall()
        material_html = ""
        for material in materials:
            delete = ""
            if access == "teacher":
                delete = f"""<form method="post" action="/materials/{material['id']}/delete"
                  onsubmit="return confirm('确定删除这份教材吗？')">{self.csrf_field()}
                  <button class="btn danger small" type="submit">删除</button></form>"""
            material_html += f"""<div class="panel" style="margin-bottom:16px">
              <div class="actions" style="justify-content:space-between"><div><span class="badge">{esc(material['kind'].upper())}</span>
              <h3 style="margin:9px 0">{esc(material['title'])}</h3></div>{delete}</div>
              {self.material_preview(material)}</div>"""
        assignments = conn.execute(
            "SELECT * FROM card_assignments WHERE lesson_id=? ORDER BY id DESC", (lesson_id,)).fetchall()
        assignment_rows = ""
        for item in assignments:
            responses = conn.execute(
                "SELECT COUNT(*) FROM card_responses WHERE assignment_id=?", (item["id"],)).fetchone()[0]
            status = '<span class="badge warn">收集回答中</span>' if item["status"] == "collecting" else '<span class="badge">已公布结果</span>'
            assignment_rows += f"""<div class="taskrow">{icon("card","row-ico teal")}<div class="grow"><a href="/assignment/{item['id']}"><b>{esc(item['title'])}</b></a>
              <div class="hint">{esc(item['description'])} · 已有 {responses} 人回答</div></div>{status}
              <a class="btn small" href="/assignment/{item['id']}">{'查看回答' if access=='teacher' else '打开任务卡'}</a></div>"""
        teacher_tools = ""
        if access == "teacher":
            cards = conn.execute(
                "SELECT * FROM task_cards WHERE teacher_id=? ORDER BY updated_at DESC", (user["id"],)).fetchall()
            card_options = "".join(
                f'<option value="{c["id"]}">{esc(c["title"])}</option>' for c in cards)
            teacher_tools = f"""<div class="grid2" style="margin-top:22px;align-items:start">
              <div class="panel"><h3 style="margin-top:0">加载教材到本堂课</h3>
              <form method="post" action="/lesson/{lesson_id}/materials" enctype="multipart/form-data">{self.csrf_field()}
              <label>教材名称</label><input name="title" required placeholder="例如：本课讲义">
              <label>上传文件（PDF / PPT / 图片 / 视频，最大 50MB）</label>
              <input name="file" type="file" accept=".pdf,.ppt,.pptx,.jpg,.jpeg,.png,.gif,.webp,.mp4,.webm,.mov,.m4v">
              <label>或填写外部链接</label><input name="external_url" placeholder="https://...">
              <label>链接类型</label><select name="kind"><option value="pdf">PDF</option><option value="ppt">PPT</option>
              <option value="image">图片</option><option value="video">视频</option></select>
              <p class="hint">上传文件和链接二选一；大视频建议填链接。</p>
              <button class="btn" style="margin-top:16px" type="submit">加载教材</button></form></div>
              <div class="panel"><h3 style="margin-top:0">发任务卡给全班</h3>
              {f'''<form method="post" action="/lesson/{lesson_id}/assignments">{self.csrf_field()}
              <label>选择我的任务卡</label><select name="card_id" required>{card_options}</select>
              <button class="btn big" style="margin-top:20px" type="submit">立即发给全班</button></form>'''
               if cards else '<p class="muted">你还没有任务卡，先去制作一张。</p>'}
              <div class="actions" style="margin-top:16px"><a class="btn secondary" href="/teacher/cards/new">制作新任务卡</a>
              <a class="btn secondary" href="/teacher/cards">我的任务卡库</a></div></div></div>"""
        body = f"""<section class="section"><div class="wrap">
          <p class="crumb"><a href="/classroom/{lesson['classroom_id']}">← {esc(lesson['classroom_name'])}</a></p>
          <div class="page-band"><span class="badge">课堂</span><h2>{esc(lesson['title'])}</h2>
          <p>{esc(lesson['description'] or '先看教材，老师发任务卡后快速回答。')}</p></div>
          <div class="sectionhead"><div><h2 style="font-size:24px">教材</h2></div></div>
          {material_html or f'<div class="panel empty">{icon("book","empty-ico")}<b>本堂课还没有教材</b>{"在下方加载 PDF、PPT、图片或视频。" if access=="teacher" else "老师加载教材后会显示在这里。"}</div>'}
          <div class="sectionhead" style="margin-top:32px"><div><h2 style="font-size:24px">任务卡</h2></div></div>
          <div class="panel">
          {assignment_rows or f'<div class="empty">{icon("card","empty-ico")}<b>本堂课还没有发放任务卡</b>{"在下方选择一张任务卡发给全班。" if access=="teacher" else "老师发卡后，这里会出现任务卡，页面会自动刷新。"}</div>'}</div>
          {teacher_tools}</div></section>
          <script>setTimeout(()=>location.reload(),30000);</script>"""
        return self.layout(lesson["title"], body, user, query.get("msg", [""])[0])

    def cards_page(self, conn, user, query):
        cards = conn.execute(
            "SELECT * FROM task_cards WHERE teacher_id=? ORDER BY updated_at DESC", (user["id"],)).fetchall()
        rows = ""
        for card in cards:
            components = json.loads(card["components_json"])
            used = conn.execute(
                "SELECT COUNT(*) FROM card_assignments WHERE card_id=?", (card["id"],)).fetchone()[0]
            rows += f"""<article class="card"><div class="card-strip"></div><span class="badge">老师专属</span>
              <h3 style="margin-top:12px">{esc(card['title'])}</h3><p class="muted">{esc(card['description'] or '暂无说明')}</p>
              <div class="meta"><span>{len(components)} 个组件</span><span>已发放 {used} 次</span></div>
              <div class="actions" style="margin-top:18px">
              <a class="btn secondary small" href="/teacher/cards/{card['id']}/edit">编辑</a>
              <form method="post" action="/teacher/cards/{card['id']}/copy">{self.csrf_field()}
              <button class="btn secondary small" type="submit">复制</button></form>
              <form method="post" action="/teacher/cards/{card['id']}/delete" onsubmit="return confirm('确定删除这张任务卡吗？已发放记录会保留。')">{self.csrf_field()}
              <button class="btn danger small" type="submit">删除</button></form></div></article>"""
        body = f"""<section class="section"><div class="wrap">
          <div class="page-band"><span class="badge">老师专属任务卡库</span><h2>我的任务卡</h2>
          <p>提前做好组件，课堂上一键发给全班。其他老师看不到你的卡。</p>
          <div class="actions" style="margin-top:18px"><a class="btn" href="/teacher/cards/new" style="background:#fff;color:var(--navy)">＋ 制作任务卡</a></div></div>
          {f'<div class="grid">{rows}</div>' if rows else f'<div class="panel empty">{icon("card","empty-ico")}<b>还没有任务卡</b>先制作一张，课堂上就能一键发给全班。<br><br><a class="btn" href="/teacher/cards/new">＋ 制作第一张任务卡</a></div>'}
          </div></section>"""
        return self.layout("我的任务卡", body, user, query.get("msg", [""])[0])

    def card_form(self, user, query, card=None):
        title = card["title"] if card else ""
        desc = card["description"] if card else ""
        components = json.loads(card["components_json"]) if card else [
            {"type": "single", "label": "你理解了吗？", "help": "", "required": True,
             "options": ["理解了", "还有疑问"], "placeholder": "", "image_url": ""}
        ]
        action = f"/teacher/cards/{card['id']}/edit" if card else "/teacher/cards/new"
        type_options = "".join(
            f'<option value="{key}">{label}</option>' for key, label in COMPONENT_TYPES.items())
        body = f"""<section class="section"><div class="wrap" style="max-width:900px">
          <div class="page-band"><span class="badge">任务卡</span><h2>{'编辑任务卡' if card else '制作任务卡'}</h2><p>组件越少越直接，学生回答越快。保存后到课堂里发放。</p></div>
          <div class="panel"><form id="card-form" method="post" action="{action}">{self.csrf_field()}
          <input type="hidden" name="components_json" id="components-json">
          <label>任务卡名称</label><input name="title" required maxlength="100" value="{esc(title)}" placeholder="例如：课中快速反馈">
          <label>任务说明</label><textarea name="description" placeholder="告诉学生这张卡要做什么">{esc(desc)}</textarea>
          <h3 style="margin-top:28px">卡片组件</h3>
          <p class="hint">按学生填写顺序添加组件。课堂互动尽量少而直接：大按钮、少打字、一步提交。</p>
          <div id="builder"></div>
          <button class="btn secondary" type="button" id="add-component">＋ 添加组件</button>
          <button class="btn big" style="margin-top:24px" type="submit">保存任务卡</button></form></div></div></section>
          <script>
          const typeOptions = `{type_options}`;
          let components = {json.dumps(components, ensure_ascii=False)};
          const builder = document.getElementById('builder');
          function render(){{
            builder.innerHTML = components.map((c,i)=>`
            <div class="builder-row">
              <div class="builder-head"><b>组件 ${{i+1}}</b>
              <button class="btn secondary small" type="button" onclick="moveComponent(${{i}},-1)">上移</button>
              <button class="btn secondary small" type="button" onclick="moveComponent(${{i}},1)">下移</button>
              <button class="btn danger small" type="button" onclick="removeComponent(${{i}})">删除</button></div>
              <div class="formgrid">
                <div><label>组件类型</label><select onchange="updateComponent(${{i}},'type',this.value)">${{typeOptions}}</select></div>
                <div><label>标题 / 问题</label><input value="${{escapeHtml(c.label||'')}}" oninput="updateComponent(${{i}},'label',this.value)" placeholder="学生看到的问题"></div>
                <div class="full"><label>补充说明</label><input value="${{escapeHtml(c.help||'')}}" oninput="updateComponent(${{i}},'help',this.value)"></div>
                <div class="full options-field"><label>选项（每行一个，单选/多选用）</label>
                <textarea oninput="updateOptions(${{i}},this.value)">${{escapeHtml((c.options||[]).join('\\n'))}}</textarea></div>
                <div class="full image-field"><label>说明图片链接</label>
                <input value="${{escapeHtml(c.image_url||'')}}" oninput="updateComponent(${{i}},'image_url',this.value)" placeholder="https://..."></div>
                <label class="check"><input type="checkbox" ${{c.required?'checked':''}} onchange="updateComponent(${{i}},'required',this.checked)"> 必填</label>
              </div>
            </div>`).join('');
            document.querySelectorAll('.builder-row').forEach((row,i)=>{{
              row.querySelector('select').value = components[i].type;
              row.querySelector('.options-field').style.display = ['single','multiple'].includes(components[i].type) ? '' : 'none';
              row.querySelector('.image-field').style.display = components[i].type==='display_image' ? '' : 'none';
            }});
          }}
          function escapeHtml(s){{return String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');}}
          function updateComponent(i,k,v){{components[i][k]=v; if(k==='type') render();}}
          function updateOptions(i,v){{components[i].options=v.split('\\n').map(x=>x.trim()).filter(Boolean);}}
          function removeComponent(i){{components.splice(i,1); render();}}
          function moveComponent(i,d){{const j=i+d; if(j<0||j>=components.length)return; [components[i],components[j]]=[components[j],components[i]]; render();}}
          document.getElementById('add-component').onclick=()=>{{components.push({{type:'single',label:'',help:'',required:true,options:['选项一','选项二'],placeholder:'',image_url:''}}); render();}};
          document.getElementById('card-form').onsubmit=()=>{{document.getElementById('components-json').value=JSON.stringify(components);}};
          render();
          </script>"""
        return self.layout("制作任务卡", body, user, query.get("msg", [""])[0])


    def component_question(self, component, index=None):
        help_html = f'<p class="hint">{esc(component.get("help"))}</p>' if component.get("help") else ""
        required = ' <span class="required">*</span>' if component.get("required") else ""
        image = ""
        if component["type"] == "display_image" and component.get("image_url"):
            image = f'<div class="material-preview"><img src="{esc(component["image_url"])}" alt=""></div>'
        num = f'<span class="q-num">{index}</span>' if index else ""
        return f'<h3>{num}{esc(component["label"])}{required}</h3>{help_html}{image}'

    def component_input(self, component, answer=None):
        cid, ctype = component["id"], component["type"]
        if ctype.startswith("display_"):
            return ""
        if ctype in ("single", "multiple", "boolean", "rating"):
            if ctype == "boolean":
                options = ["是", "否"]
            elif ctype == "rating":
                options = ["1", "2", "3", "4", "5"]
            else:
                options = component.get("options", [])
            selected = answer if isinstance(answer, list) else [answer]
            input_type = "checkbox" if ctype == "multiple" else "radio"
            return "".join(
                f"""<label class="choice"><input type="{input_type}" name="answer_{cid}" value="{esc(option)}"
                {'checked' if option in selected else ''}>{esc(option)}{' 分' if ctype=='rating' else ''}</label>"""
                for option in options)
        if ctype == "short_text":
            return f'<input name="answer_{cid}" value="{esc(answer or "")}" placeholder="快速填写">'
        if ctype == "long_text":
            return f'<textarea name="answer_{cid}" placeholder="写下你的回答">{esc(answer or "")}</textarea>'
        if ctype == "image_upload":
            current = ""
            if isinstance(answer, dict) and answer.get("file_id"):
                current = f'<div class="answer"><img src="/files/{int(answer["file_id"])}" alt="已上传图片"><div class="hint">已上传，重新选择图片可替换。</div></div>'
            return current + f'<input name="file_{cid}" type="file" accept="image/*">'
        if ctype == "checkbox":
            return f"""<label class="choice"><input type="checkbox" name="answer_{cid}" value="已确认"
              {'checked' if answer == '已确认' else ''}>我已确认</label>"""
        return ""

    def answer_display(self, component, answer):
        if answer in (None, "", []):
            return '<span class="muted">未填写</span>'
        if component["type"] == "image_upload" and isinstance(answer, dict) and answer.get("file_id"):
            return f'<img src="/files/{int(answer["file_id"])}" alt="学生上传图片" style="max-width:100%;border-radius:12px">'
        if isinstance(answer, list):
            return esc("、".join(str(x) for x in answer))
        if component["type"] == "rating":
            return esc(f"{answer} 分")
        return esc(answer)

    def assignment_page(self, conn, user, assignment_id, query):
        item = conn.execute(
            """SELECT a.*,l.title AS lesson_title,c.name AS classroom_name,u.name AS teacher_name
               FROM card_assignments a JOIN lessons l ON l.id=a.lesson_id
               JOIN classrooms c ON c.id=a.classroom_id JOIN users u ON u.id=a.teacher_id
               WHERE a.id=?""", (assignment_id,)).fetchone()
        if not item:
            return None
        room, access = self.classroom_access(conn, user, item["classroom_id"])
        if not access:
            return None
        components = json.loads(item["components_json"])
        members = conn.execute(
            """SELECT u.* FROM classroom_members m JOIN users u ON u.id=m.student_id
               WHERE m.classroom_id=? AND m.status='active' ORDER BY u.name""",
            (item["classroom_id"],)).fetchall()
        responses = conn.execute(
            """SELECT r.*,u.name,u.email FROM card_responses r JOIN users u ON u.id=r.student_id
               WHERE r.assignment_id=? ORDER BY r.updated_at""", (assignment_id,)).fetchall()
        response_by_student = {r["student_id"]: r for r in responses}
        question_html = "".join(
            f'<div class="component">{self.component_question(c, i + 1)}</div>' for i, c in enumerate(components))
        status_badge = '<span class="badge warn">收集回答中 · 不限时</span>' if item["status"] == "collecting" else '<span class="badge">已公布结果</span>'

        def complete_answers():
            blocks = ""
            for member in members:
                response = response_by_student.get(member["id"])
                answers = json.loads(response["answers_json"]) if response else {}
                rows = ""
                for component in components:
                    if component["type"].startswith("display_"):
                        continue
                    rows += f"""<div style="margin:14px 0"><b>{esc(component['label'])}</b>
                      <div class="answer">{self.answer_display(component, answers.get(component['id']))}</div></div>"""
                blocks += f"""<div class="answer-card">
                  <div class="actions" style="justify-content:space-between"><span class="user-chip"><span class="avatar">{esc(member['name'][:1])}</span><h3>{esc(member['name'])}</h3></span>
                  <span class="badge{'' if response else ' gray'}">{'已回答' if response else '未回答'}</span></div>
                  {rows}</div>"""
            return f'<div class="answers-grid">{blocks}</div>' if blocks else f'<div class="panel empty">{icon("users","empty-ico")}<b>教室里还没有学生</b>学生凭邀请码加入后，回答会显示在这里。</div>'

        main = ""
        if access in ("teacher", "admin"):
            percent = int(len(responses) * 100 / len(members)) if members else 0
            publish = ""
            if access == "teacher" and item["status"] == "collecting":
                publish = f"""<form method="post" action="/assignment/{assignment_id}/publish"
                  onsubmit="return confirm('公布后全班都能看到完整问题和每个人的回答，学生不能再修改。确定公布吗？')">{self.csrf_field()}
                  <button class="btn big" type="submit">公布结果给全班</button></form>"""
            main = f"""<div class="panel" style="margin-bottom:20px">
              <div class="actions" style="justify-content:space-between"><b>回答进度 {len(responses)}/{len(members)} 人</b><span>{percent}%</span></div>
              <div class="progress" style="margin:12px 0 18px"><i style="width:{percent}%"></i></div>{publish}</div>
              <div class="sectionhead"><div><h2>完整问题</h2></div></div><div class="panel">{question_html}</div>
              <div class="sectionhead" style="margin-top:34px"><div><h2>学生回答</h2></div></div>{complete_answers()}
              <script>
              let state='{item['status']}:{len(responses)}';
              setInterval(async()=>{{try{{const r=await fetch('/api/assignment/{assignment_id}/status');
              const d=await r.json(); const next=d.status+':'+d.responses;
              if(next!==state) location.reload();}}catch(e){{}}}},4000);
              </script>"""
        elif item["status"] == "published":
            main = f"""<div class="alert ok"><span class="a-ico">✓</span><span>老师已公布结果。下面是完整问题和全班每个人的回答。</span></div>
              <div class="sectionhead"><div><h2>完整问题</h2></div></div><div class="panel">{question_html}</div>
              <div class="sectionhead" style="margin-top:34px"><div><h2>全班回答</h2><p class="sub">共 {len(members)} 名学生，{len(responses)} 人已回答。</p></div></div>{complete_answers()}"""
        else:
            own = response_by_student.get(user["id"])
            own_answers = json.loads(own["answers_json"]) if own else {}
            fields = ""
            for idx, component in enumerate(components):
                fields += f"""<div class="component">{self.component_question(component, idx + 1)}
                  {self.component_input(component, own_answers.get(component['id']))}</div>"""
            main = f"""<div class="panel taskcard">
              <div class="taskcard-head"><span class="badge warn"><span class="dot"></span>收集回答中 · 不限时</span>
              <h2>{esc(item['title'])}</h2><p>{esc(item['description'] or '快速填写，公布前只有你和老师能看到你的回答。')}</p></div>
              <div class="taskcard-body">
              {f'<div class="alert ok"><span class="a-ico">✓</span><span>你已提交，可以在老师公布前修改。</span></div>' if own else ''}
              <form method="post" action="/assignment/{assignment_id}/answer" enctype="multipart/form-data">
              {self.csrf_field()}{fields}
              <button class="btn big sticky-submit" type="submit">{'修改并重新提交' if own else '提交回答'}</button></form></div></div>
              <script>
              setInterval(async()=>{{try{{const r=await fetch('/api/assignment/{assignment_id}/status');
              const d=await r.json(); if(d.status==='published') location.reload();}}catch(e){{}}}},4000);
              </script>"""
        body = f"""<section class="section"><div class="wrap" style="max-width:1080px">
          <p class="crumb"><a href="/lesson/{item['lesson_id']}">← {esc(item['classroom_name'])} / {esc(item['lesson_title'])}</a></p>
          <div class="page-band"><span class="badge">{'已公布结果' if item['status']=='published' else '收集回答中 · 不限时'}</span>
          <h2>{esc(item['title'])}</h2><p>{esc(item['description'] or '老师发出的任务卡，快速回答即可。')}</p></div>{main}</div></section>"""
        return self.layout(item["title"], body, user, query.get("msg", [""])[0])

    def file_access(self, conn, user, file_id):
        file_row = conn.execute("SELECT * FROM files WHERE id=?", (file_id,)).fetchone()
        if not file_row or not user:
            return None
        if user["role"] == "admin" or file_row["owner_id"] == user["id"]:
            return file_row
        material = conn.execute(
            """SELECT l.classroom_id FROM materials m JOIN lessons l ON l.id=m.lesson_id
               WHERE m.file_id=?""", (file_id,)).fetchone()
        if material:
            _, access = self.classroom_access(conn, user, material["classroom_id"])
            return file_row if access else None
        # Answer images: teacher of the assignment, the student owner, or class
        # members after the teacher publishes the result.
        for row in conn.execute(
                """SELECT a.classroom_id,a.teacher_id,a.status,r.student_id,r.answers_json
                   FROM card_responses r JOIN card_assignments a ON a.id=r.assignment_id""").fetchall():
            if f'"file_id": {file_id}' in row["answers_json"] or f'"file_id":{file_id}' in row["answers_json"]:
                if user["id"] in (row["teacher_id"], row["student_id"]):
                    return file_row
                if row["status"] == "published":
                    _, access = self.classroom_access(conn, user, row["classroom_id"])
                    return file_row if access else None
                return None
        return None


    def read_body(self):
        length = int(self.headers.get("Content-Length", "0") or 0)
        if length > MAX_REQUEST:
            raise ValueError("上传内容太大")
        return self.rfile.read(length)

    def read_form(self):
        body = self.read_body()
        content_type = self.headers.get("Content-Type", "")
        if content_type.startswith("multipart/form-data"):
            return parse_multipart(body, content_type)
        return parse_qs(body.decode("utf-8", "replace"), keep_blank_values=True), {}

    @staticmethod
    def field(form, name, default=""):
        return form.get(name, [default])[0].strip()

    @staticmethod
    def int_field(form, name, default=0):
        try:
            return int(form.get(name, [default])[0])
        except Exception:
            return default

    def create_session(self, conn, user_id):
        token = secrets.token_urlsafe(48)
        expires = (datetime.now(timezone.utc) + timedelta(days=SESSION_DAYS)).isoformat(timespec="seconds")
        conn.execute(
            "INSERT INTO sessions(token_hash,user_id,expires_at,created_at) VALUES(?,?,?,?)",
            (hashlib.sha256(token.encode()).hexdigest(), user_id, expires, now_iso()))
        conn.execute("UPDATE users SET last_login_at=? WHERE id=?", (now_iso(), user_id))
        conn.commit()
        secure = "; Secure" if COOKIE_SECURE else ""
        return f"session={token}; Path=/; Max-Age={SESSION_DAYS*86400}; HttpOnly; SameSite=Lax{secure}"

    def do_GET(self):
        parsed = urlparse(self.path)
        path, query = parsed.path, parse_qs(parsed.query)
        conn = db()
        try:
            user = self.current_user(conn)
            if path == "/healthz":
                return self.send_bytes(json.dumps({"ok": True, "service": "classroom-platform", "version": APP_VERSION}),
                                       content_type="application/json; charset=utf-8")
            if path == "/static/app.css":
                return self.send_bytes(CSS, content_type="text/css; charset=utf-8",
                                       headers=[("Cache-Control", "public, max-age=3600")])
            if path == "/":
                return self.send_bytes(self.home(conn, user, query))
            if path in ("/login", "/register"):
                if user:
                    return self.redirect("/")
                return self.send_bytes(self.auth_page(path[1:], user, query))
            if path == "/account":
                if not self.require_role(user, ("admin", "teacher", "student"), "/account"):
                    return
                return self.send_bytes(self.account_page(user, query))
            if path == "/admin":
                if not self.require_role(user, ("admin",), "/admin"):
                    return
                return self.send_bytes(self.admin_page(conn, user, query))
            if path == "/teacher":
                if not self.require_role(user, ("teacher",), "/teacher"):
                    return
                return self.send_bytes(self.teacher_home(conn, user, query))
            if path == "/teacher/classrooms/new":
                if not self.require_role(user, ("teacher",), path):
                    return
                return self.send_bytes(self.classroom_form(user, query))
            if path == "/student":
                if not self.require_role(user, ("student",), "/student"):
                    return
                return self.send_bytes(self.student_home(conn, user, query))
            if path == "/teacher/cards":
                if not self.require_role(user, ("teacher",), path):
                    return
                return self.send_bytes(self.cards_page(conn, user, query))
            if path == "/teacher/cards/new":
                if not self.require_role(user, ("teacher",), path):
                    return
                return self.send_bytes(self.card_form(user, query))
            match = re.fullmatch(r"/teacher/cards/(\d+)/edit", path)
            if match:
                if not self.require_role(user, ("teacher",), path):
                    return
                card = conn.execute(
                    "SELECT * FROM task_cards WHERE id=? AND teacher_id=?",
                    (int(match.group(1)), user["id"])).fetchone()
                if not card:
                    return self.not_found(user)
                return self.send_bytes(self.card_form(user, query, card))
            match = re.fullmatch(r"/classroom/(\d+)", path)
            if match:
                if not user:
                    return self.redirect("/login?next=" + quote(path, safe="/"))
                page = self.classroom_page(conn, user, int(match.group(1)), query)
                return self.send_bytes(page) if page else self.not_found(user)
            match = re.fullmatch(r"/classroom/(\d+)/settings", path)
            if match:
                if not self.require_role(user, ("teacher",), path):
                    return
                room, access = self.classroom_access(conn, user, int(match.group(1)))
                if access != "teacher":
                    return self.not_found(user)
                return self.send_bytes(self.classroom_form(user, query, room))
            match = re.fullmatch(r"/lesson/(\d+)", path)
            if match:
                if not user:
                    return self.redirect("/login?next=" + quote(path, safe="/"))
                page = self.lesson_page(conn, user, int(match.group(1)), query)
                return self.send_bytes(page) if page else self.not_found(user)
            match = re.fullmatch(r"/assignment/(\d+)", path)
            if match:
                if not user:
                    return self.redirect("/login?next=" + quote(path, safe="/"))
                page = self.assignment_page(conn, user, int(match.group(1)), query)
                return self.send_bytes(page) if page else self.not_found(user)
            match = re.fullmatch(r"/api/assignment/(\d+)/status", path)
            if match:
                assignment_id = int(match.group(1))
                item = conn.execute("SELECT * FROM card_assignments WHERE id=?", (assignment_id,)).fetchone()
                if not item or not user:
                    return self.send_bytes('{"error":"not found"}', 404, "application/json")
                _, access = self.classroom_access(conn, user, item["classroom_id"])
                if not access:
                    return self.send_bytes('{"error":"forbidden"}', 403, "application/json")
                responses = conn.execute(
                    "SELECT COUNT(*) FROM card_responses WHERE assignment_id=?", (assignment_id,)).fetchone()[0]
                return self.send_bytes(json.dumps({"status": item["status"], "responses": responses}),
                                       content_type="application/json")
            match = re.fullmatch(r"/api/classroom/(\d+)/latest", path)
            if match:
                classroom_id = int(match.group(1))
                _, access = self.classroom_access(conn, user, classroom_id) if user else (None, None)
                if not access:
                    return self.send_bytes('{"error":"forbidden"}', 403, "application/json")
                item = conn.execute(
                    """SELECT id,title,status FROM card_assignments WHERE classroom_id=?
                       ORDER BY id DESC LIMIT 1""", (classroom_id,)).fetchone()
                payload = {"assignment_id": item["id"], "title": item["title"], "status": item["status"]} if item else {
                    "assignment_id": None, "title": "", "status": ""}
                return self.send_bytes(json.dumps(payload, ensure_ascii=False), content_type="application/json")
            match = re.fullmatch(r"/files/(\d+)", path)
            if match:
                file_row = self.file_access(conn, user, int(match.group(1)))
                if not file_row:
                    return self.not_found(user)
                file_path = UPLOAD_DIR / file_row["stored_name"]
                if not file_path.exists():
                    return self.not_found(user)
                disposition = "inline"
                if Path(file_row["original_name"]).suffix.lower() in (".ppt", ".pptx"):
                    disposition = "attachment"
                return self.send_bytes(
                    file_path.read_bytes(), content_type=file_row["mime_type"],
                    headers=[("Content-Disposition",
                              f"{disposition}; filename*=UTF-8''{quote(file_row['original_name'])}"),
                             ("Cache-Control", "private, max-age=3600")])
            return self.not_found(user)
        except Exception as exc:
            print(f"GET error {path}: {exc!r}", flush=True)
            return self.send_bytes("服务器暂时出错，请稍后再试。", 500)
        finally:
            conn.close()

    def do_POST(self):
        path = urlparse(self.path).path
        conn = db()
        try:
            form, files = self.read_form()
            if not self.check_csrf(form):
                return self.send_bytes("页面已过期，请刷新后重试。", 400)
            user = self.current_user(conn)
            if path == "/register":
                name, email = self.field(form, "name"), self.field(form, "email").lower()
                password, next_url = form.get("password", [""])[0], self.field(form, "next", "/student")
                if not name or not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email) or len(password) < 8:
                    return self.send_bytes(self.auth_page("register", user, {"next": [next_url]},
                                                          "请填写姓名、有效邮箱，密码至少 8 位。"), 400)
                try:
                    cur = conn.execute(
                        "INSERT INTO users(email,name,password_hash,role,is_active,created_at) VALUES(?,?,?,'student',1,?)",
                        (email, name, hash_password(password), now_iso()))
                    conn.commit()
                except sqlite3.IntegrityError:
                    return self.send_bytes(self.auth_page("register", user, {"next": [next_url]},
                                                          "这个邮箱已经注册，请直接登录。"), 400)
                cookie = self.create_session(conn, cur.lastrowid)
                if not next_url.startswith("/") or next_url.startswith("//"):
                    next_url = "/student"
                return self.redirect(next_url, [("Set-Cookie", cookie)])
            if path == "/login":
                email, password = self.field(form, "email").lower(), form.get("password", [""])[0]
                next_url = self.field(form, "next", "/")
                key = f"{self.client_address[0]}:{email}"
                attempts = [t for t in LOGIN_ATTEMPTS.get(key, []) if time.time() - t < 900]
                if len(attempts) >= 10:
                    return self.send_bytes(self.auth_page("login", user, {"next": [next_url]},
                                                          "尝试次数过多，请 15 分钟后再试。"), 429)
                account = conn.execute("SELECT * FROM users WHERE email=?", (email,)).fetchone()
                if not account or not account["is_active"] or not verify_password(password, account["password_hash"]):
                    attempts.append(time.time())
                    LOGIN_ATTEMPTS[key] = attempts
                    return self.send_bytes(self.auth_page("login", user, {"next": [next_url]},
                                                          "账号或密码不正确，或账号已被停用。"), 400)
                LOGIN_ATTEMPTS.pop(key, None)
                cookie = self.create_session(conn, account["id"])
                if not next_url.startswith("/") or next_url.startswith("//") or next_url == "/":
                    next_url = {"admin": "/admin", "teacher": "/teacher", "student": "/student"}[account["role"]]
                return self.redirect(next_url, [("Set-Cookie", cookie)])
            if path == "/logout":
                token = self.cookie_map().get("session", "")
                if token:
                    conn.execute("DELETE FROM sessions WHERE token_hash=?",
                                 (hashlib.sha256(token.encode()).hexdigest(),))
                    conn.commit()
                secure = "; Secure" if COOKIE_SECURE else ""
                return self.redirect("/", [("Set-Cookie", f"session=; Path=/; Max-Age=0; HttpOnly; SameSite=Lax{secure}")])
            if path == "/account/password":
                if not self.require_role(user, ("admin", "teacher", "student"), "/account"):
                    return
                current, new = form.get("current_password", [""])[0], form.get("new_password", [""])[0]
                if len(new) < 8 or not verify_password(current, user["password_hash"]):
                    return self.send_bytes(self.account_page(user, {}, "当前密码不正确，或新密码少于 8 位。"), 400)
                conn.execute("UPDATE users SET password_hash=? WHERE id=?", (hash_password(new), user["id"]))
                token = self.cookie_map().get("session", "")
                conn.execute("DELETE FROM sessions WHERE user_id=? AND token_hash<>?",
                             (user["id"], hashlib.sha256(token.encode()).hexdigest()))
                conn.commit()
                return self.redirect("/account?msg=" + quote("密码已修改"))
            return self.app_post(conn, user, path, form, files)
        except ValueError as exc:
            return self.send_bytes(str(exc), 400)
        except Exception as exc:
            print(f"POST error {path}: {exc!r}", flush=True)
            return self.send_bytes("服务器暂时出错，请稍后再试。", 500)
        finally:
            conn.close()


    def app_post(self, conn, user, path, form, files):
        # Admin
        if path == "/admin/teachers":
            if not self.require_role(user, ("admin",), "/admin"):
                return
            name, email = self.field(form, "name"), self.field(form, "email").lower()
            password = form.get("password", [""])[0]
            if not name or not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email) or len(password) < 8:
                return self.redirect("/admin?msg=" + quote("老师姓名、邮箱或密码不符合要求"))
            try:
                conn.execute(
                    "INSERT INTO users(email,name,password_hash,role,is_active,created_at) VALUES(?,?,?,'teacher',1,?)",
                    (email, name, hash_password(password), now_iso()))
                conn.commit()
                return self.redirect("/admin?msg=" + quote(f"老师账号已创建：{email}"))
            except sqlite3.IntegrityError:
                return self.redirect("/admin?msg=" + quote("这个邮箱已经存在"))
        match = re.fullmatch(r"/admin/users/(\d+)/toggle", path)
        if match:
            if not self.require_role(user, ("admin",), "/admin"):
                return
            target_id = int(match.group(1))
            if target_id != user["id"]:
                conn.execute("UPDATE users SET is_active=1-is_active WHERE id=? AND role<>'admin'", (target_id,))
                conn.execute("DELETE FROM sessions WHERE user_id=?", (target_id,))
                conn.commit()
            return self.redirect("/admin?msg=" + quote("账号状态已更新"))
        match = re.fullmatch(r"/admin/users/(\d+)/reset-password", path)
        if match:
            if not self.require_role(user, ("admin",), "/admin"):
                return
            password = form.get("password", [""])[0]
            if len(password) >= 8:
                target_id = int(match.group(1))
                conn.execute("UPDATE users SET password_hash=? WHERE id=? AND role='teacher'",
                             (hash_password(password), target_id))
                conn.execute("DELETE FROM sessions WHERE user_id=?", (target_id,))
                conn.commit()
                return self.redirect("/admin?msg=" + quote("老师密码已重置"))
            return self.redirect("/admin?msg=" + quote("新密码至少 8 位"))

        # Teacher classrooms
        if path == "/teacher/classrooms/new":
            if not self.require_role(user, ("teacher",), path):
                return
            name = self.field(form, "name")
            if not name:
                return self.redirect(path + "?msg=" + quote("教室名称不能为空"))
            for _ in range(20):
                code = invite_code()
                try:
                    cur = conn.execute(
                        """INSERT INTO classrooms(teacher_id,name,description,invite_code,capacity,is_open,created_at,updated_at)
                           VALUES(?,?,?,?,20,?,?,?)""",
                        (user["id"], name, self.field(form, "description"), code,
                         1 if self.field(form, "is_open") == "1" else 0, now_iso(), now_iso()))
                    conn.commit()
                    return self.redirect(f"/classroom/{cur.lastrowid}?msg=" + quote("教室已创建，把邀请码发给学生"))
                except sqlite3.IntegrityError:
                    continue
            raise ValueError("邀请码生成失败，请重试")
        match = re.fullmatch(r"/classroom/(\d+)/settings", path)
        if match:
            if not self.require_role(user, ("teacher",), path):
                return
            classroom_id = int(match.group(1))
            room, access = self.classroom_access(conn, user, classroom_id)
            if access != "teacher":
                return self.not_found(user)
            conn.execute(
                "UPDATE classrooms SET name=?,description=?,is_open=?,updated_at=? WHERE id=?",
                (self.field(form, "name"), self.field(form, "description"),
                 1 if self.field(form, "is_open") == "1" else 0, now_iso(), classroom_id))
            conn.commit()
            return self.redirect(f"/classroom/{classroom_id}?msg=" + quote("教室设置已保存"))
        match = re.fullmatch(r"/classroom/(\d+)/reset-invite", path)
        if match:
            if not self.require_role(user, ("teacher",), path):
                return
            classroom_id = int(match.group(1))
            _, access = self.classroom_access(conn, user, classroom_id)
            if access != "teacher":
                return self.not_found(user)
            for _ in range(20):
                try:
                    conn.execute("UPDATE classrooms SET invite_code=?,updated_at=? WHERE id=?",
                                 (invite_code(), now_iso(), classroom_id))
                    conn.commit()
                    break
                except sqlite3.IntegrityError:
                    continue
            return self.redirect(f"/classroom/{classroom_id}?msg=" + quote("邀请码已重置"))
        match = re.fullmatch(r"/classroom/(\d+)/members/(\d+)/kick", path)
        if match:
            if not self.require_role(user, ("teacher",), path):
                return
            classroom_id, student_id = int(match.group(1)), int(match.group(2))
            _, access = self.classroom_access(conn, user, classroom_id)
            if access != "teacher":
                return self.not_found(user)
            conn.execute(
                "UPDATE classroom_members SET status='kicked',updated_at=? WHERE classroom_id=? AND student_id=?",
                (now_iso(), classroom_id, student_id))
            conn.commit()
            return self.redirect(f"/classroom/{classroom_id}?msg=" + quote("学生已踢出教室"))
        match = re.fullmatch(r"/classroom/(\d+)/lessons", path)
        if match:
            if not self.require_role(user, ("teacher",), path):
                return
            classroom_id = int(match.group(1))
            _, access = self.classroom_access(conn, user, classroom_id)
            if access != "teacher":
                return self.not_found(user)
            title = self.field(form, "title")
            if not title:
                return self.redirect(f"/classroom/{classroom_id}?msg=" + quote("课堂名称不能为空"))
            cur = conn.execute(
                "INSERT INTO lessons(classroom_id,title,description,sort_order,created_at) VALUES(?,?,?,?,?)",
                (classroom_id, title, self.field(form, "description"),
                 self.int_field(form, "sort_order"), now_iso()))
            conn.commit()
            return self.redirect(f"/lesson/{cur.lastrowid}?msg=" + quote("课堂已创建，继续加载教材或发任务卡"))

        # Student join / leave
        if path == "/student/join":
            if not self.require_role(user, ("student",), "/student"):
                return
            code = self.field(form, "invite_code").upper()
            room = conn.execute("SELECT * FROM classrooms WHERE invite_code=?", (code,)).fetchone()
            if not room:
                return self.redirect("/student?msg=" + quote("邀请码不正确"))
            if not room["is_open"]:
                return self.redirect("/student?msg=" + quote("这个教室暂时关闭加入"))
            member = conn.execute(
                "SELECT status FROM classroom_members WHERE classroom_id=? AND student_id=?",
                (room["id"], user["id"])).fetchone()
            if member and member["status"] == "active":
                return self.redirect(f"/classroom/{room['id']}?msg=" + quote("你已经在这个教室里"))
            if member and member["status"] == "kicked":
                return self.redirect("/student?msg=" + quote("你已被老师移出这个教室，不能重新加入"))
            if self.member_count(conn, room["id"]) >= room["capacity"]:
                return self.redirect("/student?msg=" + quote("教室已满 20 人，不能再加入"))
            conn.execute(
                """INSERT INTO classroom_members(classroom_id,student_id,status,joined_at,updated_at)
                   VALUES(?,?,'active',?,?)
                   ON CONFLICT(classroom_id,student_id) DO UPDATE SET status='active',joined_at=excluded.joined_at,updated_at=excluded.updated_at""",
                (room["id"], user["id"], now_iso(), now_iso()))
            conn.commit()
            return self.redirect(f"/classroom/{room['id']}?msg=" + quote("已加入教室"))
        match = re.fullmatch(r"/classroom/(\d+)/leave", path)
        if match:
            if not self.require_role(user, ("student",), "/student"):
                return
            conn.execute(
                "UPDATE classroom_members SET status='left',updated_at=? WHERE classroom_id=? AND student_id=? AND status='active'",
                (now_iso(), int(match.group(1)), user["id"]))
            conn.commit()
            return self.redirect("/student?msg=" + quote("已退出教室"))

        # Materials
        match = re.fullmatch(r"/lesson/(\d+)/materials", path)
        if match:
            if not self.require_role(user, ("teacher",), path):
                return
            lesson_id = int(match.group(1))
            lesson = conn.execute("SELECT * FROM lessons WHERE id=?", (lesson_id,)).fetchone()
            if not lesson:
                return self.not_found(user)
            _, access = self.classroom_access(conn, user, lesson["classroom_id"])
            if access != "teacher":
                return self.not_found(user)
            title = self.field(form, "title")
            upload = files.get("file")
            external_url = self.field(form, "external_url")
            if not title or (not upload and not external_url):
                return self.redirect(f"/lesson/{lesson_id}?msg=" + quote("请填写教材名称，并上传文件或填写链接"))
            file_id, kind = None, self.field(form, "kind", "pdf")
            if upload:
                ext = Path(upload["filename"]).suffix.lower()
                if ext not in MATERIAL_EXTS:
                    return self.redirect(f"/lesson/{lesson_id}?msg=" + quote("只支持 PDF、PPT、图片和视频文件"))
                kind = MATERIAL_EXTS[ext]
                file_id = save_upload(conn, user["id"], upload, "material", MAX_MATERIAL, set(MATERIAL_EXTS))
                external_url = ""
            elif not re.match(r"https?://", external_url, re.I):
                return self.redirect(f"/lesson/{lesson_id}?msg=" + quote("教材链接必须以 http:// 或 https:// 开头"))
            conn.execute(
                "INSERT INTO materials(lesson_id,title,kind,file_id,external_url,created_at) VALUES(?,?,?,?,?,?)",
                (lesson_id, title, kind, file_id, external_url, now_iso()))
            conn.commit()
            return self.redirect(f"/lesson/{lesson_id}?msg=" + quote("教材已加载到本堂课"))
        match = re.fullmatch(r"/materials/(\d+)/delete", path)
        if match:
            if not self.require_role(user, ("teacher",), path):
                return
            material = conn.execute(
                """SELECT m.*,l.classroom_id FROM materials m JOIN lessons l ON l.id=m.lesson_id
                   WHERE m.id=?""", (int(match.group(1)),)).fetchone()
            if not material:
                return self.not_found(user)
            _, access = self.classroom_access(conn, user, material["classroom_id"])
            if access != "teacher":
                return self.not_found(user)
            conn.execute("DELETE FROM materials WHERE id=?", (material["id"],))
            conn.commit()
            return self.redirect(f"/lesson/{material['lesson_id']}?msg=" + quote("教材已删除"))

        # Task cards
        if path == "/teacher/cards/new":
            if not self.require_role(user, ("teacher",), path):
                return
            title = self.field(form, "title")
            components = sanitize_components(self.field(form, "components_json"))
            if not title:
                raise ValueError("任务卡名称不能为空")
            cur = conn.execute(
                """INSERT INTO task_cards(teacher_id,title,description,components_json,created_at,updated_at)
                   VALUES(?,?,?,?,?,?)""",
                (user["id"], title, self.field(form, "description"),
                 json.dumps(components, ensure_ascii=False), now_iso(), now_iso()))
            conn.commit()
            return self.redirect("/teacher/cards?msg=" + quote("任务卡已保存到你的专属卡库"))
        match = re.fullmatch(r"/teacher/cards/(\d+)/edit", path)
        if match:
            if not self.require_role(user, ("teacher",), path):
                return
            card_id = int(match.group(1))
            components = sanitize_components(self.field(form, "components_json"))
            conn.execute(
                """UPDATE task_cards SET title=?,description=?,components_json=?,updated_at=?
                   WHERE id=? AND teacher_id=?""",
                (self.field(form, "title"), self.field(form, "description"),
                 json.dumps(components, ensure_ascii=False), now_iso(), card_id, user["id"]))
            conn.commit()
            return self.redirect("/teacher/cards?msg=" + quote("任务卡已保存"))
        match = re.fullmatch(r"/teacher/cards/(\d+)/copy", path)
        if match:
            if not self.require_role(user, ("teacher",), path):
                return
            card = conn.execute(
                "SELECT * FROM task_cards WHERE id=? AND teacher_id=?",
                (int(match.group(1)), user["id"])).fetchone()
            if card:
                conn.execute(
                    """INSERT INTO task_cards(teacher_id,title,description,components_json,created_at,updated_at)
                       VALUES(?,?,?,?,?,?)""",
                    (user["id"], card["title"] + "（副本）", card["description"],
                     card["components_json"], now_iso(), now_iso()))
                conn.commit()
            return self.redirect("/teacher/cards?msg=" + quote("任务卡已复制"))
        match = re.fullmatch(r"/teacher/cards/(\d+)/delete", path)
        if match:
            if not self.require_role(user, ("teacher",), path):
                return
            conn.execute("DELETE FROM task_cards WHERE id=? AND teacher_id=?",
                         (int(match.group(1)), user["id"]))
            conn.commit()
            return self.redirect("/teacher/cards?msg=" + quote("任务卡已删除，已发放记录保留"))

        # Send card to a lesson
        match = re.fullmatch(r"/lesson/(\d+)/assignments", path)
        if match:
            if not self.require_role(user, ("teacher",), path):
                return
            lesson_id = int(match.group(1))
            lesson = conn.execute("SELECT * FROM lessons WHERE id=?", (lesson_id,)).fetchone()
            if not lesson:
                return self.not_found(user)
            _, access = self.classroom_access(conn, user, lesson["classroom_id"])
            if access != "teacher":
                return self.not_found(user)
            card = conn.execute(
                "SELECT * FROM task_cards WHERE id=? AND teacher_id=?",
                (self.int_field(form, "card_id"), user["id"])).fetchone()
            if not card:
                return self.redirect(f"/lesson/{lesson_id}?msg=" + quote("请选择你自己的任务卡"))
            cur = conn.execute(
                """INSERT INTO card_assignments(card_id,lesson_id,classroom_id,teacher_id,title,description,components_json,status,sent_at)
                   VALUES(?,?,?,?,?,?,?,'collecting',?)""",
                (card["id"], lesson_id, lesson["classroom_id"], user["id"], card["title"],
                 card["description"], card["components_json"], now_iso()))
            conn.commit()
            return self.redirect(f"/assignment/{cur.lastrowid}?msg=" + quote("任务卡已发给全班，正在收集回答"))

        # Student answer
        match = re.fullmatch(r"/assignment/(\d+)/answer", path)
        if match:
            if not self.require_role(user, ("student",), path):
                return
            assignment_id = int(match.group(1))
            item = conn.execute("SELECT * FROM card_assignments WHERE id=?", (assignment_id,)).fetchone()
            if not item:
                return self.not_found(user)
            _, access = self.classroom_access(conn, user, item["classroom_id"])
            if access != "student":
                return self.not_found(user)
            if item["status"] == "published":
                return self.redirect(f"/assignment/{assignment_id}?msg=" + quote("老师已公布结果，回答已锁定"))
            existing = conn.execute(
                "SELECT answers_json FROM card_responses WHERE assignment_id=? AND student_id=?",
                (assignment_id, user["id"])).fetchone()
            old_answers = json.loads(existing["answers_json"]) if existing else {}
            answers = {}
            for component in json.loads(item["components_json"]):
                cid, ctype = component["id"], component["type"]
                if ctype.startswith("display_"):
                    continue
                if ctype == "multiple":
                    value = [x for x in form.get(f"answer_{cid}", []) if x in component.get("options", [])]
                elif ctype == "image_upload":
                    upload = files.get(f"file_{cid}")
                    if upload:
                        ext = Path(upload["filename"]).suffix.lower()
                        if ext not in (".jpg", ".jpeg", ".png", ".gif", ".webp"):
                            raise ValueError("回答图片只支持 JPG、PNG、GIF、WebP")
                        file_id = save_upload(conn, user["id"], upload, "answer_image",
                                              MAX_ANSWER_IMAGE, {".jpg", ".jpeg", ".png", ".gif", ".webp"})
                        value = {"file_id": file_id, "name": upload["filename"]}
                    else:
                        value = old_answers.get(cid)
                elif ctype == "checkbox":
                    value = "已确认" if self.field(form, f"answer_{cid}") == "已确认" else ""
                else:
                    value = self.field(form, f"answer_{cid}")
                    if ctype in ("single", "boolean", "rating"):
                        allowed = component.get("options", []) if ctype == "single" else (
                            ["是", "否"] if ctype == "boolean" else ["1", "2", "3", "4", "5"])
                        if value and value not in allowed:
                            raise ValueError("回答选项不正确")
                if component.get("required") and value in (None, "", []):
                    raise ValueError(f"请填写“{component['label']}”")
                answers[cid] = value
            conn.execute(
                """INSERT INTO card_responses(assignment_id,student_id,answers_json,created_at,updated_at)
                   VALUES(?,?,?,?,?)
                   ON CONFLICT(assignment_id,student_id) DO UPDATE SET answers_json=excluded.answers_json,updated_at=excluded.updated_at""",
                (assignment_id, user["id"], json.dumps(answers, ensure_ascii=False), now_iso(), now_iso()))
            conn.commit()
            return self.redirect(f"/assignment/{assignment_id}?msg=" + quote("回答已提交，老师可以看到"))

        # Publish results
        match = re.fullmatch(r"/assignment/(\d+)/publish", path)
        if match:
            if not self.require_role(user, ("teacher",), path):
                return
            assignment_id = int(match.group(1))
            item = conn.execute("SELECT * FROM card_assignments WHERE id=?", (assignment_id,)).fetchone()
            if not item or item["teacher_id"] != user["id"]:
                return self.not_found(user)
            conn.execute(
                "UPDATE card_assignments SET status='published',published_at=? WHERE id=?",
                (now_iso(), assignment_id))
            conn.commit()
            return self.redirect(f"/assignment/{assignment_id}?msg=" + quote("结果已公布给全班"))
        return self.not_found(user)


def main():
    init_db()
    server = ThreadingHTTPServer((HOST, PORT), Handler)
    print(f"{SITE_NAME} listening on http://{HOST}:{PORT} db={DB_PATH}", flush=True)
    server.serve_forever()


if __name__ == "__main__":
    main()
