#!/usr/bin/env python3
"""Draw the two rotating packings of 9 lines in R^4. Run with Python 3 (standard library).

The tables give one unit vector for each line, with the exact formulas of the
theorem. The program checks that the vectors are unit vectors, that the least
angle of both packings is arccos((sqrt(13) - 1)/6), and that 30 pairs of lines
attain it in the first packing and 28 pairs in the second one.

Each picture shows the half sphere x4 >= 0 of the sphere S^3, projected to the
space x4 = 0. The half sphere becomes a ball. A line outside this space meets
the half sphere in one point, which is drawn inside the ball. A line in this
space meets it in two opposite points; it is drawn as a diameter of the ball.
For every pair of lines with the least angle, the arc of a great circle joins
the two lines. On S^3 these arcs have the same length, in the picture they do
not. Both packings arise from the packing of 10 lines, and the missing line is
drawn dashed. The two balls turn together about the vertical axis.
"""
import itertools
import math
import os

# ---- the packings ---------------------------------------------------------------------------------
C = (math.sqrt(13) - 1) / 6              # the cosine of the least angle
Q, P, H = 1 / math.sqrt(3), math.sqrt(3) * C, math.sqrt(C)
DIAGONALS = [(Q, Q, Q, 0.0), (Q, -Q, -Q, 0.0), (-Q, Q, -Q, 0.0), (-Q, -Q, Q, 0.0)]
FURTHER = [(P, 0.0, 0.0, H), (-P, 0.0, 0.0, H), (0.0, P, 0.0, H), (0.0, -P, 0.0, H), (0.0, 0.0, P, H), (0.0, 0.0, -P, H)]
FIRST, MISSING_FIRST = DIAGONALS[1:] + FURTHER, DIAGONALS[0]
SECOND, MISSING_SECOND = DIAGONALS + FURTHER[:5], FURTHER[5]
DEGREES = f"{math.degrees(math.acos(C)):.6f}"


def dot(a, b):
    return sum(s * t for s, t in zip(a, b))


def contacts(x):
    """The pairs i < j of lines with the least angle, and the sign of their product."""
    r = []
    for i, j in itertools.combinations(range(len(x)), 2):
        product = dot(x[i], x[j])
        if abs(abs(product) - C) < 1e-13:
            r.append((i, j, 1 if product > 0 else -1))
        else:
            assert abs(product) < C - 1e-13
    return r


assert len(FIRST) == len(SECOND) == 9 and all(abs(dot(p, p) - 1) < 1e-14 for p in DIAGONALS + FURTHER)
assert 64.2618766146 < math.degrees(math.acos(C)) < 64.2618766147
assert len(contacts(FIRST)) == 30 and len(contacts(SECOND)) == 28

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CY, RAD = 170, 120                       # the height of the centres and the radius of the balls in the picture
ELEV = math.radians(19)                  # the elevation of the direction from which one sees the balls
START = 26                               # the rotation of the first picture, in degrees
STEP = 6                                 # the rotation between two stored positions, in degrees
SPEED = 7.5                              # the rotation in a second, in degrees
BALL = 5.6                               # the radius of a point in the picture

PAGE, INK, INK2, MUTED, HAZE = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69", "#e3e5e9"
BLUE, GREEN = "#2a78d6", "#149a6b"       # the further lines and the diagonals of the cube
TINT, RIM, ARC, GONE = "#8794a8", "#5b6b84", "#33415c", "#d2622a"


def place(p, turn):
    """The point `p` of the ball after a rotation, given in degrees: right, up, and towards the viewer."""
    t = math.radians(turn)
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


def unit(a):
    n = math.sqrt(dot(a, a))
    return tuple(v / n for v in a)


def opposite(p):
    return tuple(-v for v in p)


def mix(color, other, t):
    a, b = ([int(c[i:i + 2], 16) for i in (1, 3, 5)] for c in (color, other))
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


class Picture:
    """The ball with the lines `x`, centred at `cx`; after `part` degrees it is the first picture again."""

    def __init__(self, x, missing, cx, part):
        self.cx, self.missing, self.dur = cx, missing, num(part / SPEED) + "s"
        self.turns = [START + t for t in range(0, part + 1, STEP)]
        self.diagonals = [p for p in x if p[3] == 0]
        self.points = [(p, "b") for p in x if p[3] > 0] + [(s, "g") for p in self.diagonals for s in (p, opposite(p))]
        self.arcs = []                   # the arcs, with the end points in the half sphere x4 >= 0
        for i, j, sign in contacts(x):
            u, v = x[i], x[j]
            if sign < 0:                 # then one of the two lines has two opposite points; the arc ends at the nearer one
                u, v = (opposite(u), v) if u[3] == 0 else (u, opposite(v))
            assert min(u[3], v[3]) >= 0 and abs(dot(u, v) - C) < 1e-13
            self.arcs.append((u, v, BLUE if u[3] > 0 else ARC))
        self.check_loop()

    def check_loop(self):
        def at(p, turn):
            return tuple(round(v, 6) + 0.0 for v in place(p, turn))
        a, b = self.turns[0], self.turns[-1]
        assert sorted((at(p, a), g) for p, g in self.points) == sorted((at(p, b), g) for p, g in self.points)
        assert sorted((sorted((at(p, a), at(q, a))), c) for p, q, c in self.arcs) == sorted((sorted((at(p, b), at(q, b))), c) for p, q, c in self.arcs)

    def element(self, tag, static, animated):
        """An element whose attributes `animated` run through the given values."""
        attrs, anims = "", ""
        for attr, values in animated:
            attrs += f' {attr}="{values[0]}"'
            if any(v != values[0] for v in values):
                anims += f'<animate attributeName="{attr}" dur="{self.dur}" repeatCount="indefinite" values="{";".join(values)}"/>'
        return f"<{tag}{static}{attrs}>{anims}</{tag}>" if anims else f"<{tag}{static}{attrs}/>"

    def arc(self, p, q):
        """The arc of a great circle of S^3 from `p` to `q`, in two halves, each drawn as a parabola."""
        m, out = unit(tuple(a + b for a, b in zip(p, q))), []
        for end in (p, q):
            mid = unit(tuple(a + b for a, b in zip(end, m)))
            ds, ops = [], []
            for t in self.turns:
                (a, b, _), (c, d, h), (e, f, _) = place(end, t), place(mid, t), place(m, t)
                u, v = 2 * c - (a + e) / 2, 2 * d - (b + f) / 2
                ds.append("M{} {}Q{} {} {} {}".format(*(num(self.cx + RAD * s if k % 2 == 0 else CY - RAD * s)
                                                       for k, s in enumerate((a, b, u, v, e, f)))))
                ops.append(num(0.2 + 0.72 * smooth(h, -0.45, 0.35), 2))
            out.append(self.element("path", "", [("d", ds), ("stroke-opacity", ops)]))
        return "".join(out)

    def ball(self, p, name, near):
        """A point: its pale copy, or the copy in full colour that fades on the far side."""
        pos = [place(p, t) for t in self.turns]
        op = [num(smooth(q[2], -0.5, 0.2), 2) for q in pos] if near else ["1"] * len(pos)
        return self.element("circle", f' r="{BALL}" fill="url(#{name}{"" if near else "f"})"', self.centre(pos) + [("opacity", op)])

    def centre(self, pos):
        return [("cx", [num(self.cx + RAD * q[0]) for q in pos]), ("cy", [num(CY - RAD * q[1]) for q in pos])]

    def diameter(self, p, static=""):
        """The diameter of the ball on a line of the space x4 = 0."""
        pos = [place(p, t) for t in self.turns]
        return self.element("line", static, [(key, [num(centre + sign * RAD * q[k]) for q in pos]) for key, centre, sign, k in
                                             (("x1", self.cx, 1, 0), ("y1", CY, -1, 1), ("x2", self.cx, -1, 0), ("y2", CY, 1, 1))])

    def gone(self):
        """The missing line: a dashed diameter with two empty points, or one empty point."""
        p, style = self.missing, f' stroke="{GONE}" stroke-width="1.2" stroke-dasharray="3 2.4"'
        ends = [p, opposite(p)] if p[3] == 0 else [p]
        return ((self.diameter(p, style + ' stroke-opacity=".7"') if p[3] == 0 else "")
                + "".join(self.element("circle", f' r="{BALL}" fill="{PAGE}"{style}', self.centre([place(q, t) for t in self.turns])) for q in ends))

    def draw(self):
        return [
            f'<ellipse cx="{self.cx}" cy="{CY + RAD + 18}" rx="{round(RAD * 0.8)}" ry="10" fill="url(#shadow)"/>',
            f'<circle cx="{self.cx}" cy="{CY}" r="{RAD}" fill="url(#glass)" stroke="{RIM}" stroke-opacity=".28"/>',
            self.gone(),
            f'<g stroke="{mix(GREEN, "#71819c", 0.5)}" stroke-width="1" opacity=".6">', *(self.diameter(p) for p in self.diagonals), "</g>",
            f'<circle cx="{self.cx}" cy="{CY}" r="1.8" fill="{RIM}"/>',
            "<g>", *(self.ball(p, g, False) for p, g in self.points), "</g>",
            *(f'<g fill="none" stroke="{c}" stroke-width="1.5" stroke-linecap="round">' + "\n".join(self.arc(p, q) for p, q, k in self.arcs if k == c) + "</g>"
              for c in (ARC, BLUE)),
            "<g>", *(self.ball(p, g, True) for p, g in self.points), "</g>"]


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, HAZE, haze)}"/>' for o, c in stops) + "</radialGradient>")


TX = 556                                 # the left edge of the text


def legend(y, fill, text):
    return f'<circle cx="{TX + 8}" cy="{y - 5}" r="5.6" {fill}/><text x="{TX + 26}" y="{y}">{text}</text>'


def sample(y, color, text):
    return (f'<line x1="{TX}" y1="{y - 5}" x2="{TX + 16}" y2="{y - 5}" stroke="{color}" stroke-width="1.7" stroke-linecap="round"/>'
            f'<text x="{TX + 26}" y="{y}">{text}</text>')


def caption(cx, first, second, third):
    return (f'<text x="{cx}" y="346" font-size="15" font-weight="600" fill="{INK}" text-anchor="middle">{first}</text>'
            f'<text x="{cx}" y="370" font-size="14" fill="{INK2}" text-anchor="middle">{second}</text>'
            f'<text x="{cx}" y="391" font-size="14" fill="{INK2}" text-anchor="middle">{third}</text>')


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    left, right = Picture(FIRST, MISSING_FIRST, 148, 360), Picture(SECOND, MISSING_SECOND, 408, 90)
    note = ["Left: the half sphere x₄ ≥ 0 of S³,", "projected to a ball. A line is drawn as", "its point with x₄ > 0, or as a diameter",
            "if x₄ = 0. Not true to scale."]
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
        f'font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">The two optimal packings of 9 lines in four-dimensional space</title>',
        '<desc id="d">Two rotating balls; each one is the projection of the half sphere x4 ≥ 0 of the three-sphere. The packing of 10 lines consists of the four '
        'diagonals of a cube and of six further lines, the vertices of a regular octahedron inside the ball. In the first packing of 9 lines a diagonal is missing, '
        'and 30 arcs join the pairs of lines with the least angle. In the second one a further line is missing, and there are 28 arcs. '
        f'The least angle of both packings is approximately {DEGREES} degrees.</desc>',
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
        *left.draw(), *right.draw(),
        caption(left.cx, "First packing", "30 pairs of lines in contact", "one diagonal is missing"),
        caption(right.cx, "Second packing", "28 pairs of lines in contact", "one further line is missing"),
        # the text
        f'<text x="{TX}" y="50" font-size="13" fill="{MUTED}">Line packings in four dimensions</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35"><tspan x="{TX}" y="80">9 lines,</tspan>'
        f'<tspan x="{TX}" y="108">two packings</tspan></text>',
        f'<g font-size="14" fill="{INK2}">',
        legend(140, 'fill="url(#g)"', "diagonals of a cube"),
        legend(164, 'fill="url(#b)"', "further lines"),
        legend(188, f'fill="{PAGE}" stroke="{GONE}" stroke-width="1.2" stroke-dasharray="3 2.4"', "the missing tenth line"),
        sample(212, BLUE, "contact of two further lines"),
        sample(236, ARC, "contact with a diagonal"),
        "</g>",
        f'<text font-size="12.5" fill="{MUTED}">' + "".join(f'<tspan x="{TX}" y="{265 + 17 * k}">{t}</tspan>' for k, t in enumerate(note)) + "</text>",
        f'<line x1="{TX}" y1="334" x2="{W - 44}" y2="334" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="360" font-size="12" fill="{MUTED}">Least angle: arccos ((√13 − 1)/6)</text>',
        f'<text x="{TX}" y="393" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">≈ {DEGREES}°</text>',
        "</svg>"]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "9-lines.svg")
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
