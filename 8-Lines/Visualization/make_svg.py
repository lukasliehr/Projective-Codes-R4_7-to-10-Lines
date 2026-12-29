#!/usr/bin/env python3
"""Draw the rotating packing of 8 lines in R^4. Run with Python 3 (standard library).

The table gives one unit vector for each line, with the exact formulas of the
theorem. The program checks that the vectors are unit vectors, that the least
angle is arccos(sqrt(2) - 1), and that 24 pairs of lines attain it.

Each line meets the sphere S^3 in two opposite points. The 16 points (z, w) of
the packing lie on the torus |z| = sqrt(2 - sqrt(2)), |w| = sqrt(sqrt(2) - 1).
The picture shows this torus as a torus of revolution: the phase of z is the
angle about the vertical axis, and the phase of w is the angle around the tube.
So the two phases are true, the distances are not. For every pair of lines with
the least angle, two opposite curves on the torus join the points of the two
lines. The curves are invariant under a rotation by 90 degrees about the axis,
so the animation stores a quarter turn of them and repeats it.
"""
import itertools
import math
import os

# ---- the packing ----------------------------------------------------------------------------------
C = math.sqrt(2) - 1                     # the cosine of the least angle
A, B = math.sqrt(2 - math.sqrt(2)), math.sqrt(C)
D = A / math.sqrt(2)
X = [(A, 0.0, B, 0.0), (A, 0.0, -B, 0.0), (D, D, 0.0, B), (D, D, 0.0, -B),
     (0.0, A, B, 0.0), (0.0, A, -B, 0.0), (-D, D, 0.0, B), (-D, D, 0.0, -B)]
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
assert N_LINES == 8 and all(abs(dot(p, p) - 1) < 1e-14 for p in X)
assert 65.5301994792 < math.degrees(math.acos(C)) < 65.5301994793
assert len(CONTACTS) == 24
assert {(i, j) for i, j, _ in CONTACTS} == {(i, j) for i, j in itertools.combinations(range(8), 2) if i // 2 != j // 2}

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY = 226, 204                        # the place of the centre of the torus in the picture
UNIT = 80.0                              # the length of a unit in the picture
RING, TUBE = 1.55, 0.7                   # the radii of the torus
ELEV = math.radians(40)                  # the elevation of the camera
STEPS = 60                               # stored positions of a full turn: every 6 degrees
PIECES = 6                               # a curve is drawn as a polygon with this number of sides
SHIFT = math.radians(45)                 # the angle around the tube of the phase 0
BALL = 7.2                               # the radius of a point in the picture
DUR = 48                                 # the time of a full turn, in seconds
PAGE, INK, INK2, MUTED, HAZE = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69", "#e3e5e9"
BLUE, GREEN, VIOLET, ORANGE = "#2a78d6", "#149a6b", "#7a5bc9", "#d6842d"      # the four pairs of lines
COLOR = {"b": BLUE, "g": GREEN, "v": VIOLET, "o": ORANGE}
TURNS = [math.radians(8) + 2 * j * math.pi / STEPS for j in range(STEPS + 1)]
QUARTER = TURNS[:STEPS // 4 + 1]


def place(a, b, turn):
    """The place in the picture of the point of the torus with the phases a, b after a rotation, and the cosine of the angle between the
    normal of the torus and the direction to the camera (positive: the front of the torus)."""
    b += SHIFT
    r, height = RING + TUBE * math.cos(b), TUBE * math.sin(b)
    right, depth = r * math.cos(a + turn), r * math.sin(a + turn)
    front = -math.cos(b) * math.sin(a + turn) * math.cos(ELEV) + math.sin(b) * math.sin(ELEV)
    return CX + UNIT * right, CY - UNIT * (height * math.cos(ELEV) + depth * math.sin(ELEV)), front


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def mix(color, other, t):
    a, b = ([int(c[i:i + 2], 16) for i in (1, 3, 5)] for c in (color, other))
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def animation(tag, attr, values, extra=""):
    """An animation through the given values, one for every 6 degrees."""
    return f'<{tag} attributeName="{attr}"{extra} dur="{DUR * (len(values) - 1) // STEPS}s" repeatCount="indefinite" values="{";".join(values)}"/>'


def curve(point_of):
    """A curve that is given by PIECES+1 points (right, up, front) for every rotation; its colour fades on the far side."""
    ds, colors, widths = [], [], []
    for turn in QUARTER:
        q = [point_of(k / PIECES, turn) for k in range(PIECES + 1)]
        ds.append("M" + "L".join(f"{num(x)} {num(y)}" for x, y, _ in q))
        d = q[PIECES // 2][2]
        colors.append(mix(INK2, HAZE, min(0.88, max(0.08, 0.5 - 0.75 * d))))
        widths.append(num(1.7 + 0.6 * d, 2))
    return (f'<path d="{ds[0]}" stroke="{colors[0]}" stroke-width="{widths[0]}">' + animation("animate", "d", ds)
            + animation("animate", "stroke", colors) + animation("animate", "stroke-width", widths) + "</path>")


def phases(p):
    return math.atan2(p[1], p[0]), math.atan2(p[3], p[2])


def opposite(p):
    return tuple(-v for v in p)


POINTS = [(phases(s), "bgvo"[i // 2], i % 2) for i, p in enumerate(X) for s in (p, opposite(p))]
CURVES = []                              # the start, and the differences of the phases along the curve
for i, j, sign in CONTACTS:
    for s in (1, -1):
        (a, b), (c, d) = phases(tuple(s * v for v in X[i])), phases(tuple(s * sign * v for v in X[j]))
        CURVES.append((a, b, math.remainder(c - a, 2 * math.pi), math.remainder(d - b, 2 * math.pi)))
# either both phases change, by 45 and 90 degrees, or only the first one, by 90 degrees
assert sorted({(round(math.degrees(abs(u))), round(math.degrees(abs(v)))) for _, _, u, v in CURVES}) == [(45, 90), (90, 0)]


def ball(a, b, g, second):
    """A moving point: a pale copy, and over it a copy in full colour that fades on the far side. The second line of a pair has a white centre."""
    q = [place(a, b, t) for t in TURNS]
    pos = [f"{num(x)} {num(y)}" for x, y, _ in q]
    rad = [num(BALL * (1 + 0.1 * d), 2) for _, _, d in q]
    near = [num(min(1.0, max(0.0, 0.5 + 1.1 * d)), 2) for _, _, d in q]
    r = animation("animate", "r", rad)
    return (f'<g transform="translate({pos[0]})">' + animation("animateTransform", "transform", pos, ' type="translate"')
            + f'<circle r="{rad[0]}" fill="url(#{g}f)">{r}</circle><circle r="{rad[0]}" fill="url(#{g})" opacity="{near[0]}">{r}'
            + animation("animate", "opacity", near) + "</circle>" + (f'<circle r="2.9" fill="{PAGE}"/>' if second else "") + "</g>")


def check_loop():
    """After 90 degrees the curves stand where curves stood at the beginning."""
    def at(turn):
        return sorted(sorted(tuple(round(v, 6) + 0.0 for v in place(a + s * u, b + s * v, turn)) for s in (0, 0.5, 1)) for a, b, u, v in CURVES)
    assert at(QUARTER[0]) == at(QUARTER[-1])


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, HAZE, haze)}"/>' for o, c in stops) + "</radialGradient>")


TX = 462                                 # the left edge of the text


def pair(x, y, g):
    return (f'<circle cx="{x}" cy="{y}" r="6.4" fill="url(#{g})"/><circle cx="{x + 17}" cy="{y}" r="6.4" fill="url(#{g})"/>'
            f'<circle cx="{x + 17}" cy="{y}" r="2.6" fill="{PAGE}"/>')


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    note = ["Left: the torus in S³ that contains the 16 points, drawn as a", "torus of revolution. A line is drawn as two opposite points,", "a contact as two curves. Lengths are not true to scale."]
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">The optimal packing of 8 lines in four-dimensional space</title>',
        '<desc id="d">The 8 lines meet the unit sphere of four-dimensional space in 16 points on a torus, which is drawn as a rotating torus of revolution. The lines '
        'form four pairs, and two lines have the least angle exactly when they belong to different pairs. These 24 pairs of lines are joined by 48 curves on the '
        f'torus. The least angle is approximately {DEGREES} degrees.</desc>',
        "<defs>", *(gradient(g, c) + gradient(g + "f", c, 0.55) for g, c in COLOR.items()),
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".17"/><stop offset=".6" stop-color="#141a2a" stop-opacity=".05"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>', "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="396" rx="150" ry="11" fill="url(#shadow)"/>',
        # the torus: in a projection without perspective its picture is the ellipse of the middle circle of the tube, thickened by the radius of the tube
        *(f'<ellipse cx="{CX}" cy="{CY}" rx="{num(UNIT * RING)}" ry="{num(UNIT * RING * math.sin(ELEV))}" fill="none" stroke="{c}" stroke-width="{num(2 * UNIT * TUBE * q)}"/>'
          for q, c in ((1.0, "#e4e7ec"), (0.86, "#e9ebef"), (0.7, "#eef0f3"), (0.5, "#f3f4f6"), (0.28, "#f7f8f9"))),
        '<g fill="none" stroke-linecap="round" stroke-linejoin="round">',
        *(curve(lambda s, t, e=e: place(e[0] + s * e[2], e[1] + s * e[3], t)) for e in CURVES), "</g>",
        *(ball(a, b, g, second) for (a, b), g, second in POINTS),
        f'<text x="{TX}" y="50" font-size="13" fill="{MUTED}">Line packings in four dimensions</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35"><tspan x="{TX}" y="80">8 lines</tspan>'
        f'<tspan x="{TX}" y="108">24 pairs of lines in contact</tspan></text>',
        *(pair(TX + 8 + 58 * k, 139, g) for k, g in enumerate("bgvo")),
        f'<g font-size="14" fill="{INK2}"><text x="{TX}" y="172">Four pairs of lines, one colour for each pair</text>'
        f'<text x="{TX}" y="200">Two lines are in contact exactly when they</text><text x="{TX}" y="219">belong to different pairs</text></g>',
        f'<text font-size="12.5" fill="{MUTED}">' + "".join(f'<tspan x="{TX}" y="{258 + 18 * k}">{t}</tspan>' for k, t in enumerate(note)) + "</text>",
        f'<line x1="{TX}" y1="320" x2="{W - 44}" y2="320" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="349" font-size="12" fill="{MUTED}">Least angle between lines: arccos (√2 − 1)</text>',
        f'<text x="{TX}" y="383" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">≈ {DEGREES}°</text>', "</svg>"]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "8-lines.svg")
    check_loop()
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
