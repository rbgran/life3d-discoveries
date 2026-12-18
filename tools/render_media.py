#!/usr/bin/env python3
"""Render the showcase movies in media/ from patterns/ (Python 3 + Pillow + ffmpeg).

Each movie also gets an animated GIF preview (<id>.gif) next to its MP4.

Each frame is an orthographic 3D view of the exact sparse-grid simulation; cells are
coloured by height (z). Usage:  python3 tools/render_media.py [movie_id ...]
"""
import json, math, os, subprocess, sys
from PIL import Image, ImageDraw, ImageFont

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
import verify as V  # exact step() on the unbounded sparse grid

W, H, FPS = 960, 600, 30
FONT = "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"
FONTB = "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"

MOVIES = [
    # id, pattern, ticks, ticks per frame, title
    ("01_twin_barrel_gun_56_p33", "gun_twin_barrel_56_p33", 200, 1, "56-cell twin-barrel 3D glider gun (P=33)"),
    ("02_single_barrel_gun_60_p33", "gun_single_barrel_60_p33", 200, 1, "60-cell single-barrel 3D glider gun (P=33)"),
    ("03_reflector_180_16cell", "reflector_180_16cell", 220, 1, "16-cell reusable 180-degree reflector"),
    ("04_eater_4cell_tetrahedron", "eater_4cell_tetrahedron", 100, 1, "4-cell tetrahedron reusable c/5 eater"),
    ("05_sr_latch_gun_cavity_set", "latch_gun_cavity_set_56cell", 200, 1, "Gun-cavity SR latch: SET pulse ignites the P=33 gun"),
    ("06_silent_shuttle_latch_p124", "latch_shuttle_hold1_44cell", 248, 1, "Silent shuttle latch, STATE 1 (P=124)"),
    ("07_synth_6ships_to_reflector", "synth_6glider_reflector_16cell", 160, 1, "Six c/5 ships synthesize the 16-cell reflector"),
    ("08_oscillator_p46", "oscillator_p46_S3-5_B6-8-11-12", 138, 1, "24-cell P=46 oscillator in S3-5/B6,8,11,12"),
    ("09_bays5766_eater_7cell", "bays5766_eater_7cell", 72, 1, "Bays 5766: 7-cell reusable glider eater (far approach)"),
]

AZ, EL = math.radians(35), math.radians(28)

FRAMING_MARGIN = {"04_eater_4cell_tetrahedron": 4, "09_bays5766_eater_7cell": 3,
                  "08_oscillator_p46": 3, "06_silent_shuttle_latch_p124": 5}

def proj(x, y, z):
    xr = x * math.cos(AZ) - y * math.sin(AZ)
    yr = x * math.sin(AZ) + y * math.cos(AZ)
    return xr, yr * math.sin(EL) - z * math.cos(EL), yr * math.cos(EL) + z * math.sin(EL)

def shade(rgb, f):
    return tuple(max(0, min(255, int(c * f))) for c in rgb)

def height_color(t):
    a, b = (90, 200, 255), (255, 190, 100)
    return tuple(int(a[i] + (b[i] - a[i]) * t) for i in range(3))

def cube(draw, cx, cy, s, col):
    h = s / 2
    top = [(cx, cy - h), (cx + h * 0.95, cy - h * 0.5), (cx, cy), (cx - h * 0.95, cy - h * 0.5)]
    left = [(cx - h * 0.95, cy - h * 0.5), (cx, cy), (cx, cy + h), (cx - h * 0.95, cy + h * 0.5)]
    right = [(cx, cy), (cx + h * 0.95, cy - h * 0.5), (cx + h * 0.95, cy + h * 0.5), (cx, cy + h)]
    draw.polygon(left, fill=shade(col, 0.62))
    draw.polygon(right, fill=shade(col, 0.8))
    draw.polygon(top, fill=shade(col, 1.1))

# Movies that start from a far approach: the stored incoming glider is backed off this many
# periods upstream into empty space, so the clip shows the glider flying in from a distance.
FAR_APPROACH = {"09_bays5766_eater_7cell": 5}


def far_start(p, k):
    """Catalyst plus the stored incoming glider backed off k periods upstream."""
    v = p["verification"]
    cat = {tuple(c) for c in v["parts"]["catalyst"]}
    gl = {tuple(c) for c in v["parts"]["incoming_ship"]}
    motion = V.ship_motion(gl, p["rule"])
    assert motion is not None
    _, disp = motion
    return cat | V.back_off(gl, disp, k)


def simulate(pid, ticks, stride, mid=None):
    p = json.load(open(os.path.join(ROOT, "patterns", pid + ".json")))
    cur = {tuple(c) for c in p["cells"]}
    if mid in FAR_APPROACH:
        cur = far_start(p, FAR_APPROACH[mid])
    frames = [(0, set(cur))]
    for t in range(1, ticks + 1):
        cur = V.step(cur, p["rule"])
        if t % stride == 0:
            frames.append((t, set(cur)))
    return p, frames

def render(mid, pid, ticks, stride, title):
    p, frames = simulate(pid, ticks, stride, mid)
    # Camera framing: fit the initial pattern plus a margin, so emitted ships may leave the frame
    # but the object of interest stays large.
    init = frames[0][1]
    mnx = min(c[0] for c in init); mxx = max(c[0] for c in init)
    mny = min(c[1] for c in init); mxy = max(c[1] for c in init)
    mnz = min(c[2] for c in init); mxz = max(c[2] for c in init)
    M = FRAMING_MARGIN.get(mid, 8)
    pts = [proj(x, y, z) for x in (mnx - M, mxx + M) for y in (mny - M, mxy + M) for z in (mnz - M, mxz + M)]
    xs = [q[0] for q in pts]; ys = [q[1] for q in pts]
    pad = 60
    sx = (W - 2 * pad) / max(1e-6, max(xs) - min(xs) + 1.5)
    sy = (H - 2 * pad - 50) / max(1e-6, max(ys) - min(ys) + 1.5)
    s = max(3.0, min(sx, sy, 40.0))
    ox = W / 2 - s * (max(xs) + min(xs)) / 2
    oy = H / 2 + 25 - s * (max(ys) + min(ys)) / 2
    zs = [c[2] for _, st in frames for c in st] or [0]
    z0, z1 = min(zs), max(zs)
    fb, fr = ImageFont.truetype(FONTB, 24), ImageFont.truetype(FONT, 18)
    out = os.path.join(ROOT, "media", mid + ".mp4")
    ff = subprocess.Popen(["ffmpeg", "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "rgb24",
                           "-s", f"{W}x{H}", "-r", str(FPS), "-i", "-", "-c:v", "libx264", "-pix_fmt",
                           "yuv420p", "-crf", "23", "-movflags", "+faststart", out], stdin=subprocess.PIPE)
    hold = FPS  # 1 s hold on the first and last frames
    for i, (t, st) in enumerate(frames):
        img = Image.new("RGB", (W, H), (11, 16, 32))
        d = ImageDraw.Draw(img)
        items = sorted(((proj(*c), c) for c in st), key=lambda q: q[0][2])
        for (px, py, _), c in items:
            tt = (c[2] - z0) / (z1 - z0) if z1 > z0 else 0.5
            cube(d, ox + s * px, oy + s * py, s * 0.92, height_color(tt))
        d.text((24, 16), title, font=fb, fill=(230, 236, 255))
        d.text((24, 50), f"{p['rule']}   t = {t}   population = {len(st)}", font=fr, fill=(160, 176, 226))
        reps = hold if i in (0, len(frames) - 1) else 1
        for _ in range(reps):
            ff.stdin.write(img.tobytes())
    ff.stdin.close()
    ff.wait()
    return out, os.path.getsize(out), len(frames)

def make_gif(mid, width=480):
    """Animated GIF preview (used for the inline README previews) from the MP4."""
    src = os.path.join(ROOT, "media", mid + ".mp4")
    dst = os.path.join(ROOT, "media", mid + ".gif")
    vf = (f"fps=15,scale={width}:-1:flags=lanczos,split[a][b];[a]palettegen=max_colors=128[p];"
          "[b][p]paletteuse=dither=bayer:bayer_scale=4")
    subprocess.run(["ffmpeg", "-y", "-loglevel", "error", "-i", src, "-filter_complex", vf, "-loop", "0", dst], check=True)
    return dst, os.path.getsize(dst)


if __name__ == "__main__":
    want = set(sys.argv[1:])
    os.makedirs(os.path.join(ROOT, "media"), exist_ok=True)
    for m in MOVIES:
        if want and m[0] not in want:
            continue
        out, size, n = render(*m)
        print(f"{os.path.relpath(out, ROOT)}  {size/1e6:.2f} MB  {n} frames", flush=True)
        g, gsize = make_gif(m[0])
        print(f"{os.path.relpath(g, ROOT)}  {gsize/1e6:.2f} MB", flush=True)
