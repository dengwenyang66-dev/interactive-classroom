import http.cookiejar
import json
import os
import re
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
        _, url, page = post_multipart(teacher, f"/lesson/{lesson_id}/materials", {
            "csrf": csrf(page), "title": "本课讲义", "external_url": "", "kind": "pdf",
        }, {"file": ("lesson.pdf", "application/pdf", b"%PDF-1.4 test")})
        assert "本课讲义" in page and "/files/" in page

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

        _, _, lesson = get(teacher, f"/lesson/{lesson_id}")
        _, url, page = post(teacher, f"/lesson/{lesson_id}/assignments", {
            "csrf": csrf(lesson), "card_id": card_id})
        assignment_id = re.search(r"/assignment/(\d+)", url).group(1)
        assert "回答进度 0/2" in page

        answers = [("理解了", "我觉得人物很勇敢"), ("还有疑问", "我想再听一遍")]
        for student, (choice, text) in zip(students, answers):
            _, _, page = get(student, f"/assignment/{assignment_id}")
            assert "你理解了吗" in page
            _, url, page = post_multipart(student, f"/assignment/{assignment_id}/answer", {
                "csrf": csrf(page), "answer_c2": choice, "answer_c3": text,
            }, {"file_c4": ("work.png", "image/png", b"\x89PNG\r\n\x1a\n")})
            assert "回答已提交" in page and text in page
            other = answers[1][1] if text == answers[0][1] else answers[0][1]
            assert other not in page

        _, _, page = get(teacher, f"/assignment/{assignment_id}")
        assert "回答进度 2/2" in page
        assert "我觉得人物很勇敢" in page and "我想再听一遍" in page
        _, url, page = post(teacher, f"/assignment/{assignment_id}/publish", {"csrf": csrf(page)})
        assert "已公布结果" in page
        for student in students:
            _, _, page = get(student, f"/assignment/{assignment_id}")
            assert "完整问题" in page and "小明" in page and "小红" in page
            assert "我觉得人物很勇敢" in page and "我想再听一遍" in page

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
        print("ALL CLASSROOM TESTS PASSED")
    finally:
        proc.terminate()
        try:
            out, _ = proc.communicate(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            out, _ = proc.communicate()
        if proc.returncode not in (0, -15):
            print(out)
