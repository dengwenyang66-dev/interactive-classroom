import http.cookiejar
import json
import os
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time
import urllib.parse
import urllib.request
import uuid
from pathlib import Path

BASE = "http://127.0.0.1:18098"

def opener():
    return urllib.request.build_opener(
        urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar()))

def get(client, path):
    with client.open(BASE + path, timeout=8) as r:
        return r.status, r.geturl(), r.read().decode(errors="replace")

def post(client, path, data):
    req = urllib.request.Request(BASE + path, data=urllib.parse.urlencode(data).encode(), method="POST")
    with client.open(req, timeout=8) as r:
        return r.status, r.geturl(), r.read().decode(errors="replace")

def post_multipart(client, path, fields, files=None):
    boundary = "----test" + uuid.uuid4().hex
    chunks = []
    for name, value in fields.items():
        chunks.append(f"--{boundary}\r\nContent-Disposition: form-data; name=\"{name}\"\r\n\r\n{value}\r\n".encode())
    for name, (filename, content_type, data) in (files or {}).items():
        chunks.append((f"--{boundary}\r\nContent-Disposition: form-data; name=\"{name}\"; "
                       f"filename=\"{filename}\"\r\nContent-Type: {content_type}\r\n\r\n").encode() + data + b"\r\n")
    chunks.append(f"--{boundary}--\r\n".encode())
    req = urllib.request.Request(BASE + path, data=b"".join(chunks), method="POST",
                                 headers={"Content-Type": f"multipart/form-data; boundary={boundary}"})
    with client.open(req, timeout=8) as r:
        return r.status, r.geturl(), r.read().decode(errors="replace")

def csrf(page):
    return re.search(r'name="csrf" value="([^"]+)"', page).group(1)

def playback_csrf(page):
    return re.search(r'id="playback-csrf" value="([^"]+)"', page).group(1)

def get_json(client, path):
    status, _, page = get(client, path)
    assert status == 200, page
    return json.loads(page)

def make_slide_fixtures(tmp):
    assert shutil.which("soffice") and shutil.which("pdftoppm"), "PPT/PDF conversion tools required"
    fodp = """<?xml version="1.0" encoding="UTF-8"?>
<office:document xmlns:office="urn:oasis:names:tc:opendocument:xmlns:office:1.0" xmlns:style="urn:oasis:names:tc:opendocument:xmlns:style:1.0" xmlns:text="urn:oasis:names:tc:opendocument:xmlns:text:1.0" xmlns:draw="urn:oasis:names:tc:opendocument:xmlns:drawing:1.0" xmlns:fo="urn:oasis:names:tc:opendocument:xmlns:xsl-fo-compatible:1.0" xmlns:presentation="urn:oasis:names:tc:opendocument:xmlns:presentation:1.0" xmlns:svg="urn:oasis:names:tc:opendocument:xmlns:svg-compatible:1.0" office:mimetype="application/vnd.oasis.opendocument.presentation" office:version="1.2">
<office:automatic-styles><style:page-layout style:name="pm1"><style:page-layout-properties fo:page-width="25.4cm" fo:page-height="14.288cm"/></style:page-layout>
<style:style style:name="title" style:family="presentation"><style:text-properties fo:font-size="32pt" fo:font-weight="bold"/></style:style></office:automatic-styles>
<office:master-styles><style:master-page style:name="Default" style:page-layout-name="pm1"/></office:master-styles>
<office:body><office:presentation>
<draw:page draw:name="page1" draw:master-page-name="Default"><draw:frame presentation:style-name="title" presentation:class="title" svg:x="2cm" svg:y="4cm" svg:width="21cm" svg:height="3cm"><draw:text-box><text:p>第一页：课堂播放测试</text:p></draw:text-box></draw:frame></draw:page>
<draw:page draw:name="page2" draw:master-page-name="Default"><draw:frame presentation:style-name="title" presentation:class="title" svg:x="2cm" svg:y="4cm" svg:width="21cm" svg:height="3cm"><draw:text-box><text:p>第二页：学生同步翻页</text:p></draw:text-box></draw:frame></draw:page>
</office:presentation></office:body></office:document>"""
    source = Path(tmp) / "slides.fodp"
    source.write_text(fodp, encoding="utf-8")
    for fmt in ("pptx", "pdf"):
        subprocess.run([
            "soffice", "--headless", "--norestore",
            f"-env:UserInstallation=file://{Path(tmp) / 'lo-profile'}",
            "--convert-to", fmt, "--outdir", tmp, str(source),
        ], check=True, capture_output=True, text=True, timeout=120)
    return (Path(tmp) / "slides.pptx").read_bytes(), (Path(tmp) / "slides.pdf").read_bytes()

def make_video(tmp):
    if shutil.which("ffmpeg"):
        target = Path(tmp) / "lesson.mp4"
        subprocess.run([
            "ffmpeg", "-y", "-f", "lavfi", "-i", "color=c=blue:s=320x180:d=2",
            "-f", "lavfi", "-i", "sine=frequency=440:duration=2",
            "-shortest", "-pix_fmt", "yuv420p", str(target),
        ], check=True, capture_output=True, text=True, timeout=60)
        return target.read_bytes()
    return b"\x00\x00\x00\x18ftypmp42" + b"0" * 100

with tempfile.TemporaryDirectory() as tmp:
    env = os.environ.copy()
    env.update({
        "CLASSROOM_DB": str(Path(tmp) / "classroom.db"),
        "CLASSROOM_UPLOADS": str(Path(tmp) / "uploads"),
        "COURSE_PORT": "18098",
        "COURSE_ADMIN_EMAIL": "admin@test.local",
        "COURSE_ADMIN_PASSWORD": "AdminTest123!",
    })
    proc = subprocess.Popen([sys.executable, "app.py"], cwd=Path(__file__).parent, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    try:
        for _ in range(60):
            try:
                if get(opener(), "/healthz")[0] == 200:
                    break
            except Exception:
                time.sleep(0.1)
        else:
            raise RuntimeError("server did not start")

        admin = opener()
        _, _, login = get(admin, "/login")
        _, url, page = post(admin, "/login", {
            "csrf": csrf(login), "email": "admin@test.local",
            "password": "AdminTest123!", "next": "/admin"})
        assert url.endswith("/admin") and "创建老师账号" in page
        _, url, page = post(admin, "/admin/teachers", {
            "csrf": csrf(page), "name": "王老师", "email": "teacher@test.local",
            "password": "Teacher123!"})
        assert "teacher@test.local" in page

        teacher = opener()
        _, _, login = get(teacher, "/login")
        _, url, page = post(teacher, "/login", {
            "csrf": csrf(login), "email": "teacher@test.local",
            "password": "Teacher123!", "next": "/teacher"})
        assert url.endswith("/teacher")
        _, _, form = get(teacher, "/teacher/classrooms/new")
        _, url, page = post(teacher, "/teacher/classrooms/new", {
            "csrf": csrf(form), "name": "周六阅读班", "description": "测试教室", "is_open": "1"})
        classroom_id = re.search(r"/classroom/(\d+)", url).group(1)
        invite = re.search(r'class="invite">([A-Z0-9]{6})<', page).group(1)

        students = []
        for idx, name in enumerate(["小明", "小红"], 1):
            student = opener()
            _, _, register = get(student, "/register")
            _, url, page = post(student, "/register", {
                "csrf": csrf(register), "name": name,
                "email": f"student{idx}@test.local", "password": "Student123!", "next": "/student"})
            _, url, page = post(student, "/student/join", {
                "csrf": csrf(page), "invite_code": invite})
            assert f"/classroom/{classroom_id}" in url and "周六阅读班" in page
            students.append(student)

        _, _, room = get(teacher, f"/classroom/{classroom_id}")
        _, url, page = post(teacher, f"/classroom/{classroom_id}/lessons", {
            "csrf": csrf(room), "title": "第 1 课", "description": "互动测试", "sort_order": "1"})
        lesson_id = re.search(r"/lesson/(\d+)", url).group(1)
        pptx_data, pdf_data = make_slide_fixtures(tmp)
        _, url, page = post_multipart(teacher, f"/lesson/{lesson_id}/materials", {
            "csrf": csrf(page), "title": "课堂PPT", "external_url": "", "kind": "ppt",
        }, {"file": ("lesson.pptx",
                     "application/vnd.openxmlformats-officedocument.presentationml.presentation",
                     pptx_data)})
        assert "课堂PPT" in page and "转换成 2 页播放画面" in page, page
        assert "打开 / 下载" not in page
        _, _, page = get(teacher, f"/lesson/{lesson_id}")
        _, url, page = post_multipart(teacher, f"/lesson/{lesson_id}/materials", {
            "csrf": csrf(page), "title": "本课讲义", "external_url": "", "kind": "pdf",
        }, {"file": ("lesson.pdf", "application/pdf", pdf_data)})
        assert "本课讲义" in page and "转换成 2 页播放画面" in page, page
        _, _, page = get(teacher, f"/lesson/{lesson_id}")
        png = bytes.fromhex(
            "89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c489"
            "0000000a49444154789c6360000000020001e221bc330000000049454e44ae426082")
        _, url, page = post_multipart(teacher, f"/lesson/{lesson_id}/materials", {
            "csrf": csrf(page), "title": "课堂图片", "external_url": "", "kind": "image",
        }, {"file": ("picture.png", "image/png", png)})
        assert "课堂图片" in page
        _, _, page = get(teacher, f"/lesson/{lesson_id}")
        _, url, page = post_multipart(teacher, f"/lesson/{lesson_id}/materials", {
            "csrf": csrf(page), "title": "课堂视频", "external_url": "", "kind": "video",
        }, {"file": ("lesson.mp4", "video/mp4", make_video(tmp))})
        assert "课堂视频" in page

        # Start classroom playback and verify teacher/student synchronization.
        _, _, page = get(teacher, f"/lesson/{lesson_id}")
        _, url, page = post(teacher, f"/lesson/{lesson_id}/playback/start", {"csrf": csrf(page)})
        assert url.endswith(f"/lesson/{lesson_id}/play") or f"/lesson/{lesson_id}/play?" in url
        assert "功能框" in page and "教材切换" in page and "发任务卡" in page
        assert "学生名单" in page and "结束上课" in page and "打开 / 下载" not in page
        state = get_json(teacher, f"/api/lesson/{lesson_id}/playback")
        assert state["is_live"] and state["material"]["title"] == "课堂PPT"
        assert state["material"]["page_count"] == 2 and state["material"]["page"] == 1
        assert state["material"]["page_image_url"].startswith("/files/")
        teacher_token = playback_csrf(page)
        _, _, control_page = post(teacher, f"/api/lesson/{lesson_id}/playback/control", {
            "csrf": teacher_token, "action": "set_page", "page": "2"})
        state = json.loads(control_page)
        assert state["material"]["page"] == 2
        student_state = get_json(students[0], f"/api/lesson/{lesson_id}/playback")
        assert student_state["material"]["title"] == "课堂PPT"
        assert student_state["material"]["page"] == 2
        _, _, student_play = get(students[0], f"/lesson/{lesson_id}/play")
        assert "等待老师发任务卡" in student_play and "跟随老师" in student_play
        assert "上一页" in student_play  # controls exist in DOM but page-controls hidden for students
        conn = sqlite3.connect(Path(tmp) / "classroom.db")
        ppt_file_id, pdf_material_id, video_material_id = conn.execute(
            """SELECT (SELECT file_id FROM materials WHERE title='课堂PPT'),
                      (SELECT id FROM materials WHERE title='本课讲义'),
                      (SELECT id FROM materials WHERE title='课堂视频')""").fetchone()
        conn.close()
        try:
            get(students[0], f"/files/{ppt_file_id}")
            raise AssertionError("student must not download original PPT")
        except Exception as exc:
            assert "404" in str(exc), exc
        _, _, control_page = post(teacher, f"/api/lesson/{lesson_id}/playback/control", {
            "csrf": teacher_token, "action": "select_material", "material_id": str(pdf_material_id)})
        state = json.loads(control_page)
        assert state["material"]["title"] == "本课讲义" and state["material"]["page_count"] == 2
        _, _, control_page = post(teacher, f"/api/lesson/{lesson_id}/playback/control", {
            "csrf": teacher_token, "action": "select_material", "material_id": str(video_material_id)})
        state = json.loads(control_page)
        assert state["material"]["kind"] == "video" and state["material"]["media_url"].startswith("/files/")
        _, _, control_page = post(teacher, f"/api/lesson/{lesson_id}/playback/control", {
            "csrf": teacher_token, "action": "video", "video_state": "playing", "video_position": "1.25"})
        state = json.loads(control_page)
        assert state["video"]["state"] == "playing" and state["video"]["position"] >= 1.25

        components = [
            {"type": "display_text", "label": "先想一想，再回答", "help": "", "required": False, "options": []},
            {"type": "single", "label": "你理解了吗？", "help": "", "required": True, "options": ["理解了", "还有疑问"]},
            {"type": "short_text", "label": "用一句话说说你的想法", "help": "", "required": True, "options": []},
            {"type": "image_upload", "label": "上传你的作品图片", "help": "", "required": False, "options": []},
        ]
        _, _, card_form = get(teacher, "/teacher/cards/new")
        _, url, page = post(teacher, "/teacher/cards/new", {
            "csrf": csrf(card_form), "title": "课中快速反馈", "description": "快速回答",
            "components_json": json.dumps(components, ensure_ascii=False)})
        assert "课中快速反馈" in page
        card_id = re.search(r"/teacher/cards/(\d+)/edit", page).group(1)

        _, _, lesson = get(teacher, f"/lesson/{lesson_id}/play")
        _, url, page = post(teacher, f"/lesson/{lesson_id}/assignments", {
            "csrf": playback_csrf(lesson), "card_id": card_id, "return_to": "play"})
        assert f"/lesson/{lesson_id}/play" in url and "功能框" in page
        state = get_json(teacher, f"/api/lesson/{lesson_id}/playback")
        assignment_id = state["assignment"]["id"]
        assert state["assignment"]["responses"] == 0

        answers = [("理解了", "我觉得人物很勇敢"), ("还有疑问", "我想再听一遍")]
        for student, (choice, text) in zip(students, answers):
            _, _, page = get(student, f"/lesson/{lesson_id}/play")
            assert "你理解了吗" in page and "任务卡" in page
            _, url, page = post_multipart(student, f"/assignment/{assignment_id}/answer", {
                "csrf": csrf(page), "answer_c2": choice, "answer_c3": text, "return_to": "play",
            }, {"file_c4": ("work.png", "image/png", b"\x89PNG\r\n\x1a\n")})
            assert "回答已提交" in page and text in page
            other = answers[1][1] if text == answers[0][1] else answers[0][1]
            assert other not in page

        _, _, answers = get(teacher, f"/lesson/{lesson_id}/play/answers")
        assert "2/2 人已回答" in answers
        assert "我觉得人物很勇敢" in answers and "我想再听一遍" in answers
        _, _, page = get(teacher, f"/lesson/{lesson_id}/play")
        _, url, page = post(teacher, f"/assignment/{assignment_id}/publish",
                            {"csrf": csrf(page), "return_to": "play"})
        assert "结果已公布" in page and "完整问题和全班回答" in page
        state = get_json(students[0], f"/api/lesson/{lesson_id}/playback")
        assert state["view_mode"] == "results" and state["assignment"]["status"] == "published"
        for student in students:
            _, _, page = get(student, f"/lesson/{lesson_id}/play")
            assert "完整问题" in page and "小明" in page and "小红" in page
            assert "我觉得人物很勇敢" in page and "我想再听一遍" in page
        _, _, page = get(teacher, f"/lesson/{lesson_id}/play")
        _, _, control_page = post(teacher, f"/api/lesson/{lesson_id}/playback/control", {
            "csrf": playback_csrf(page), "action": "show_material"})
        assert json.loads(control_page)["view_mode"] == "material"
        _, _, page = get(teacher, f"/lesson/{lesson_id}/play")
        _, url, page = post(teacher, f"/lesson/{lesson_id}/playback/end",
                            {"csrf": playback_csrf(page)})
        assert f"/lesson/{lesson_id}" in url and "已结束上课" in page
        assert not get_json(teacher, f"/api/lesson/{lesson_id}/playback")["is_live"]

        # Exit and kick rules
        _, _, room = get(students[0], f"/classroom/{classroom_id}")
        _, url, page = post(students[0], f"/classroom/{classroom_id}/leave", {"csrf": csrf(room)})
        assert url.endswith("/student") or "/student?" in url
        _, _, room = get(teacher, f"/classroom/{classroom_id}")
        kick = re.search(rf"/classroom/{classroom_id}/members/(\d+)/kick", room)
        assert kick
        _, url, page = post(teacher, f"/classroom/{classroom_id}/members/{kick.group(1)}/kick",
                            {"csrf": csrf(room)})
        assert "学生已踢出" in page
        print("ALL CLASSROOM PLAYBACK TESTS PASSED")
    finally:
        proc.terminate()
        try:
            out, _ = proc.communicate(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            out, _ = proc.communicate()
        if proc.returncode not in (0, -15):
            print(out)
