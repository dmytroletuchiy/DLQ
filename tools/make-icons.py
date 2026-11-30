"""Draws the DLQ icon -- the existential quantifier struck through, "does not
exist" -- and writes the site's icon files:

  web/favicon.svg            the vector icon
  web/favicon.ico            16, 32 and 48 px (PNG images in an ICO container)
  web/apple-touch-icon.png   180 px, square (iOS rounds the corners itself)

Standard library only: the shapes are rasterized here with supersampling.
usage: python -I tools/make-icons.py
"""
import math
import os
import struct
import sys
import zlib

BACKGROUND = "#1f3f8f"
FOREGROUND = "#ffffff"
STROKE = "#ff8a4c"
CORNER = 14  # corner radius of the 64x64 tile
# The reversed E (an E open on the left), stroke 6, round caps and joins.
E_POINTS = [(17, 16), (46, 16), (46, 48), (17, 48)]
E_BAR = [(21, 32), (46, 32)]
E_WIDTH = 6.0
# The stroke through it.
SLASH = [(14, 53), (50, 11)]
SLASH_WIDTH = 5.5


def svg():
    path = "M{} {}h{}v{}H{}M{} {}h{}".format(
        E_POINTS[0][0], E_POINTS[0][1], E_POINTS[1][0] - E_POINTS[0][0], E_POINTS[2][1] - E_POINTS[1][1],
        E_POINTS[3][0], E_BAR[0][0], E_BAR[0][1], E_BAR[1][0] - E_BAR[0][0])
    return (
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">\n'
        "  <title>DLQ</title>\n"
        f'  <rect width="64" height="64" rx="{CORNER}" fill="{BACKGROUND}"/>\n'
        f'  <path d="{path}" fill="none" stroke="{FOREGROUND}" stroke-width="{E_WIDTH:g}" '
        'stroke-linecap="round" stroke-linejoin="round"/>\n'
        f'  <path d="M{SLASH[0][0]} {SLASH[0][1]}L{SLASH[1][0]} {SLASH[1][1]}" stroke="{STROKE}" '
        f'stroke-width="{SLASH_WIDTH:g}" stroke-linecap="round"/>\n'
        "</svg>\n"
    )


def rgb(hex_color):
    return tuple(int(hex_color[i:i + 2], 16) for i in (1, 3, 5))


def segment_distance(x, y, a, b):
    (ax, ay), (bx, by) = a, b
    dx, dy = bx - ax, by - ay
    t = max(0.0, min(1.0, ((x - ax) * dx + (y - ay) * dy) / (dx * dx + dy * dy)))
    return math.hypot(x - (ax + t * dx), y - (ay + t * dy))


E_SEGMENTS = list(zip(E_POINTS, E_POINTS[1:])) + [tuple(E_BAR)]
COLORS = (rgb(BACKGROUND), rgb(FOREGROUND), rgb(STROKE))


def color_at(x, y, rounded):
    if not (0 <= x <= 64 and 0 <= y <= 64):
        return None
    if rounded:
        cx = min(max(x, CORNER), 64 - CORNER)
        cy = min(max(y, CORNER), 64 - CORNER)
        if (x - cx) ** 2 + (y - cy) ** 2 > CORNER * CORNER:
            return None
    if segment_distance(x, y, *SLASH) <= SLASH_WIDTH / 2:
        return COLORS[2]
    if min(segment_distance(x, y, a, b) for a, b in E_SEGMENTS) <= E_WIDTH / 2:
        return COLORS[1]
    return COLORS[0]


def render(size, rounded=True, samples=6):
    """RGBA rows; each pixel averages samples x samples points (straight alpha)."""
    scale = 64 / size
    rows = []
    for j in range(size):
        row = bytearray()
        for i in range(size):
            r = g = b = covered = 0
            for sj in range(samples):
                for si in range(samples):
                    c = color_at((i + (si + 0.5) / samples) * scale, (j + (sj + 0.5) / samples) * scale, rounded)
                    if c:
                        r, g, b, covered = r + c[0], g + c[1], b + c[2], covered + 1
            if covered:
                row += bytes((round(r / covered), round(g / covered), round(b / covered), round(255 * covered / samples ** 2)))
            else:
                row += b"\0\0\0\0"
        rows.append(bytes(row))
    return rows


def png(rows):
    size = len(rows)

    def chunk(kind, data):
        return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", zlib.crc32(kind + data) & 0xFFFFFFFF)

    raw = b"".join(b"\0" + r for r in rows)
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", size, size, 8, 6, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(raw, 9)) + chunk(b"IEND", b""))


def ico(images):
    """An ICO file holding PNG images: [(size, png bytes)]."""
    header = struct.pack("<HHH", 0, 1, len(images))
    offset = 6 + 16 * len(images)
    entries, data = b"", b""
    for size, image in images:
        entries += struct.pack("<BBBBHHII", size % 256, size % 256, 0, 0, 1, 32, len(image), offset + len(data))
        data += image
    return header + entries + data


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(sys.argv[0])))
    web = os.path.join(root, "web")
    with open(os.path.join(web, "favicon.svg"), "w", encoding="utf-8", newline="\n") as f:
        f.write(svg())
    with open(os.path.join(web, "favicon.ico"), "wb") as f:
        f.write(ico([(s, png(render(s))) for s in (16, 32, 48)]))
    with open(os.path.join(web, "apple-touch-icon.png"), "wb") as f:
        f.write(png(render(180, rounded=False, samples=4)))
    for name in ("favicon.svg", "favicon.ico", "apple-touch-icon.png"):
        print(name, os.path.getsize(os.path.join(web, name)), "bytes")


if __name__ == "__main__":
    main()
