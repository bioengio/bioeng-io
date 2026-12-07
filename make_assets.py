"""Generate bioeng.io brand assets.

The mark: horizontal bars whose lengths follow a cosine, so the stack reads as a list of
headlines and as a double helix seen edge-on at the same time. One shape, both meanings,
and it survives being shrunk to 16px because it is only five rectangles.
"""
import math, pathlib
from PIL import Image, ImageDraw, ImageFont

OUT = pathlib.Path(__file__).resolve().parent / 'static'
OUT.mkdir(exist_ok=True)

INDIGO = (47, 59, 162)
PAPER  = (247, 248, 247)
INK    = (22, 24, 26)
WHITE  = (255, 255, 255)

# five bars, widths pinching toward the middle like a helix waist
PHASES = [0.0, 0.25, 0.5, 0.75, 1.0]
def widths():
    return [0.30 + 0.70 * abs(math.cos(p * math.pi)) for p in PHASES]

def draw_mark(d, x, y, size, fg, bars=None, fill_ratio=0.56):
    """Draw the mark inside a size x size box at (x, y)."""
    ws = bars or widths()
    n = len(ws)
    pitch = size / n
    bar_h = pitch * fill_ratio
    for i, w in enumerate(ws):
        bw = size * w
        bx = x + (size - bw) / 2
        by = y + i * pitch + (pitch - bar_h) / 2
        r = bar_h / 2
        d.rounded_rectangle([bx, by, bx + bw, by + bar_h], radius=r, fill=fg)

# Optical sizing: shrinking the five-bar mark to 16px turns it to mush, so the small
# sizes get a three-bar version with less padding and fatter bars. Same idea, drawn for
# the pixel budget it actually has.
SMALL_BARS = [1.0, 0.40, 1.0]

def icon(px: int) -> Image.Image:
    S = 8
    small = px <= 32
    bars = SMALL_BARS if small else None
    pad_f = 0.07 if small else 0.11
    img = Image.new("RGBA", (px * S, px * S), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    pad = px * S * pad_f
    d.rounded_rectangle([0, 0, px * S - 1, px * S - 1],
                        radius=px * S * (0.19 if small else 0.22), fill=INDIGO)
    draw_mark(d, pad, pad, px * S - 2 * pad, WHITE, bars=bars,
              fill_ratio=0.66 if small else 0.56)
    return img.resize((px, px), Image.LANCZOS)

for n in (16, 32, 48, 180, 512):
    icon(n).save(OUT / f"icon-{n}.png")

# multi-size .ico for legacy
icon(48).save(OUT / "favicon.ico", sizes=[(48, 48)],
              append_images=[icon(16), icon(32)])

# SVG: hand-written so it stays sharp at any size and weighs nothing
ws = widths()
bars = []
for i, w in enumerate(ws):
    pitch = 44 / len(ws)
    bh = pitch * 0.56
    bw = 44 * w
    bx = 10 + (44 - bw) / 2
    by = 10 + i * pitch + (pitch - bh) / 2
    bars.append(f'<rect x="{bx:.2f}" y="{by:.2f}" width="{bw:.2f}" '
                f'height="{bh:.2f}" rx="{bh/2:.2f}" fill="#fff"/>')
svg = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">'
       '<rect width="64" height="64" rx="14" fill="#2f3ba2"/>'
       + "".join(bars) + '</svg>')
(OUT / "favicon.svg").write_text(svg)

# bare mark, for the masthead: indigo on transparent
bars2 = [b.replace('fill="#fff"', 'fill="currentColor"') for b in bars]
svg2 = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="8 8 48 48">'
        + "".join(bars2) + '</svg>')
(OUT / "mark.svg").write_text(svg2)

# Open Graph card
def og():
    S = 2
    W, H = 1200 * S, 630 * S
    img = Image.new("RGB", (W, H), PAPER)
    d = ImageDraw.Draw(img)
    d.rectangle([0, H - 14 * S, W, H], fill=INDIGO)
    m = 190 * S
    draw_mark(d, 110 * S, (H - m) / 2 - 20 * S, m, INDIGO)
    def font(sz):
        for p in ("/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf",
                  "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"):
            try:
                return ImageFont.truetype(p, sz)
            except OSError:
                continue
        return ImageFont.load_default()
    d.text((330 * S, 232 * S), "bioeng.io", font=font(96 * S), fill=INK)
    d.text((334 * S, 350 * S), "Bioengineering news, research and community",
           font=font(29 * S), fill=(110, 116, 114))
    return img.resize((1200, 630), Image.LANCZOS)

og().save(OUT / "og.png")
print("wrote:", ", ".join(sorted(p.name for p in OUT.iterdir())))
