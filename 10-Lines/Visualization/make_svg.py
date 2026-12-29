#!/usr/bin/env python3
"""Draw the rotating packing of 10 lines in R^4. Run with Python 3 (standard library).

The table gives one unit vector for each line, with the exact formulas of the
theorem. The program checks that the vectors are unit vectors, that the least
angle is arccos((sqrt(13) - 1)/6), and that 36 pairs of lines attain it.

The picture shows the half sphere x4 >= 0 of the sphere S^3, projected to the
space x4 = 0. The half sphere becomes a ball. A line outside this space meets
the half sphere in one point, which is drawn inside the ball. A line in this
space meets it in two opposite points; it is drawn as a diameter of the ball.
For every pair of lines with the least angle, the arc of a great circle joins
the two lines. On S^3 these arcs have the same length, in the picture they do
not. The packing is invariant under a rotation by 90 degrees about the vertical
axis, so the animation stores a quarter turn and repeats it.
"""
import itertools
import math
import os

# ---- the packing ----------------------------------------------------------------------------------
C = (math.sqrt(13) - 1) / 6              # the cosine of the least angle
Q, P, H = 1 / math.sqrt(3), math.sqrt(3) * C, math.sqrt(C)
DIAGONALS = [(Q, Q, Q, 0.0), (Q, -Q, -Q, 0.0), (-Q, Q, -Q, 0.0), (-Q, -Q, Q, 0.0)]
FURTHER = [(P, 0.0, 0.0, H), (-P, 0.0, 0.0, H), (0.0, P, 0.0, H), (0.0, -P, 0.0, H), (0.0, 0.0, P, H), (0.0, 0.0, -P, H)]
X = DIAGONALS + FURTHER
N_LINES = len(X)
DEGREES = f"{math.degrees(math.acos(C)):.6f}"


def dot(a, b):
    return sum(s * t for s, t in zip(a, b))


CONTACTS = []                            # two lines i < j with the least angle, and the sign of their product
for i, j in itertools.combinations(range(N_LINES), 2):
    product = dot(X[i], X[j])
    if abs(abs(product) - C) < 1e-13:
        CONTACTS.append((i, j, 1 if product > 0 else -1))
    else:
        assert abs(product) < C - 1e-13
DEGREE = [sum(i in e[:2] for e in CONTACTS) for i in range(N_LINES)]
assert N_LINES == 10 and all(abs(dot(p, p) - 1) < 1e-14 for p in X)
assert 64.2618766146 < math.degrees(math.acos(C)) < 64.2618766147
assert len(CONTACTS) == 36 and DEGREE == [6] * 4 + [8] * 6

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY, RAD = 226, 210, 168              # the centre and the radius of the ball in the picture
ELEV = math.radians(19)                  # the elevation of the direction from which one sees the ball
START = math.radians(26)                 # the rotation of the first picture
TURN = 2 * math.pi / 4                   # the stored part of a turn
STEPS = 15                               # stored positions of this part: every 6 degrees
DUR = "12s"                              # the time of this part
BALL = 6.6                               # the radius of a point in the picture

PAGE, INK, INK2, MUTED, HAZE = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69", "#e3e5e9"
BLUE, GREEN = "#2a78d6", "#149a6b"       # the further lines and the diagonals of the cube
TINT, RIM, ARC = "#8794a8", "#5b6b84", "#33415c"


def place(p, j):
    """The point `p` of the ball in picture number `j`: right, up, and towards the viewer."""
    t = START + TURN * j / STEPS
    x, y, z = math.cos(t) * p[0] - math.sin(t) * p[1], math.sin(t) * p[0] + math.cos(t) * p[1], p[2]
    return y, math.cos(ELEV) * z - math.sin(ELEV) * x, math.cos(ELEV) * x + math.sin(ELEV) * z


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def smooth(x, lo, hi):
    t = min(1.0, max(0.0, (x - lo) / (hi - lo)))
    return t * t * (3 - 2 * t)


def element(tag, static, animated):
    """An element whose attributes `animated` run through the given values."""
    attrs, anims = "", ""
    for attr, values in animated:
        attrs += f' {attr}="{values[0]}"'
        if any(v != values[0] for v in values):
            anims += f'<animate attributeName="{attr}" dur="{DUR}" repeatCount="indefinite" values="{";".join(values)}"/>'
    return f"<{tag}{static}{attrs}>{anims}</{tag}>" if anims else f"<{tag}{static}{attrs}/>"


def unit(a):
    n = math.sqrt(dot(a, a))
    return tuple(v / n for v in a)


def arc(p, q):
    """The arc of a great circle of S^3 from `p` to `q`, in two halves, each drawn as a parabola."""
    m, out = unit(tuple(a + b for a, b in zip(p, q))), []
    for end in (p, q):
        mid = unit(tuple(a + b for a, b in zip(end, m)))
        ds, ops = [], []
        for j in range(STEPS + 1):
            (a, b, _), (c, d, h), (e, f, _) = place(end, j), place(mid, j), place(m, j)
            u, v = 2 * c - (a + e) / 2, 2 * d - (b + f) / 2
            ds.append("M{} {}Q{} {} {} {}".format(*(num(CX + RAD * t if k % 2 == 0 else CY - RAD * t)
                                                   for k, t in enumerate((a, b, u, v, e, f)))))
            ops.append(num(0.2 + 0.72 * smooth(h, -0.45, 0.35), 2))
        out.append(element("path", "", [("d", ds), ("stroke-opacity", ops)]))
    return "".join(out)


def ball(p, name, near):
    """A point: its pale copy, or the copy in full colour that fades on the far side."""
    pos = [place(p, j) for j in range(STEPS + 1)]
    op = [num(smooth(q[2], -0.5, 0.2), 2) for q in pos] if near else ["1"] * len(pos)
    return element("circle", f' r="{BALL}" fill="url(#{name}{"" if near else "f"})"',
                   [("cx", [num(CX + RAD * q[0]) for q in pos]), ("cy", [num(CY - RAD * q[1]) for q in pos]), ("opacity", op)])


def diameter(p):
    """The diameter of the ball on a line of the space x4 = 0."""
    frames = [place(p, j) for j in range(STEPS + 1)]
    return element("line", "", [(key, [num(centre + sign * RAD * q[k]) for q in frames])
                                for key, centre, sign, k in (("x1", CX, 1, 0), ("y1", CY, -1, 1), ("x2", CX, -1, 0), ("y2", CY, 1, 1))])


def mix(color, other, t):
    a, b = ([int(c[i:i + 2], 16) for i in (1, 3, 5)] for c in (color, other))
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, HAZE, haze)}"/>' for o, c in stops) + "</radialGradient>")


def opposite(p):
    return tuple(-v for v in p)


POINTS = [(p, "b") for p in FURTHER] + [(s, "g") for p in DIAGONALS for s in (p, opposite(p))]
ARCS = []                                # the arcs, with the end points in the half sphere x4 >= 0
for i, j, sign in CONTACTS:
    u, v = X[i], X[j]
    if sign < 0:                         # then one of the two lines has two opposite points; the arc ends at the nearer one
        u, v = (opposite(u), v) if u[3] == 0 else (u, opposite(v))
    assert min(u[3], v[3]) >= 0 and abs(dot(u, v) - C) < 1e-13
    ARCS.append((u, v, BLUE if i >= 4 else ARC))


def check_loop():
    """After the stored part of the turn the picture is the first picture again."""
    first, last = ([(tuple(round(v, 6) + 0.0 for v in place(p, j)), g) for p, g in POINTS] for j in (0, STEPS))
    assert sorted(first) == sorted(last)
    first, last = (sorted((sorted(tuple(round(v, 6) + 0.0 for v in place(p, j)) for p in e[:2]), e[2]) for e in ARCS) for j in (0, STEPS))
    assert first == last


TX = 462                                 # the left edge of the text


def legend(y, name, text):
    return (f'<circle cx="{TX + 9}" cy="{y - 5}" r="6" fill="url(#{name})"/><text x="{TX + 28}" y="{y}">{text}</text>')


def sample(y, color, text):
    return (f'<line x1="{TX}" y1="{y - 5}" x2="{TX + 18}" y2="{y - 5}" stroke="{color}" stroke-width="1.7" stroke-linecap="round"/>'
            f'<text x="{TX + 28}" y="{y}">{text}</text>')


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    note = ["Left: the half sphere x₄ ≥ 0 of S³, projected to a ball. A line is", "drawn as its point with x₄ > 0, or as a diameter if x₄ = 0.",
            "Lengths and angles are not true to scale."]
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
        f'font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">The optimal packing of 10 lines in four-dimensional space</title>',
        '<desc id="d">The half sphere x4 ≥ 0 of the three-sphere, projected to a rotating ball. Four lines are the diagonals of a cube '
        'with its vertices on the boundary of the ball. Six further lines are the vertices of a regular octahedron inside the ball. The 36 arcs join the pairs of lines with '
        f'the least angle, which is approximately {DEGREES} degrees.</desc>',
        "<defs>", gradient("b", BLUE), gradient("bf", BLUE, 0.52), gradient("g", GREEN), gradient("gf", GREEN, 0.52),
        f'<radialGradient id="glass"><stop offset="0" stop-color="{TINT}" stop-opacity=".02"/>'
        f'<stop offset=".7" stop-color="{TINT}" stop-opacity=".05"/>'
        f'<stop offset=".92" stop-color="{RIM}" stop-opacity=".12"/>'
        f'<stop offset="1" stop-color="{RIM}" stop-opacity=".30"/></radialGradient>',
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".19"/>'
        '<stop offset=".6" stop-color="#141a2a" stop-opacity=".06"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>',
        "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="{CY + RAD + 24}" rx="{round(RAD * 0.8)}" ry="13" fill="url(#shadow)"/>',
        f'<circle cx="{CX}" cy="{CY}" r="{RAD}" fill="url(#glass)" stroke="{RIM}" stroke-opacity=".28"/>',
        f'<g stroke="{mix(GREEN, "#71819c", 0.5)}" stroke-width="1.1" opacity=".6">', *(diameter(p) for p in DIAGONALS), "</g>",
        f'<circle cx="{CX}" cy="{CY}" r="2" fill="{RIM}"/>',
        "<g>", *(ball(p, g, False) for p, g in POINTS), "</g>",
        *(f'<g fill="none" stroke="{c}" stroke-width="1.7" stroke-linecap="round">' + "\n".join(arc(p, q) for p, q, k in ARCS if k == c) + "</g>" for c in (ARC, BLUE)),
        "<g>", *(ball(p, g, True) for p, g in POINTS), "</g>",
        # the text
        f'<text x="{TX}" y="50" font-size="13" fill="{MUTED}">Line packings in four dimensions</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35"><tspan x="{TX}" y="80">10 lines</tspan>'
        f'<tspan x="{TX}" y="108">36 pairs of lines in contact</tspan></text>',
        f'<g font-size="14" fill="{INK2}">',
        legend(144, "g", "4 lines: the diagonals of a cube"),
        legend(170, "b", "6 further lines: a regular octahedron"),
        sample(202, BLUE, "12 contacts of two further lines"),
        sample(228, ARC, "24 contacts of a further line and a diagonal"),
        "</g>",
        f'<text font-size="12.5" fill="{MUTED}">' + "".join(f'<tspan x="{TX}" y="{266 + 18 * k}">{t}</tspan>' for k, t in enumerate(note)) + "</text>",
        f'<line x1="{TX}" y1="326" x2="{W - 44}" y2="326" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="355" font-size="12" fill="{MUTED}">Least angle between lines: arccos ((√13 − 1)/6)</text>',
        f'<text x="{TX}" y="389" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">≈ {DEGREES}°</text>',
        "</svg>"]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "10-lines.svg")
    check_loop()
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
