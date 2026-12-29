# Optimal packings of 7, 8, 9 and 10 lines in four-dimensional space

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains Lean 4 formalizations of the solution of the following problem for 7, 8, 9
and 10 lines: how should $n$ lines through the origin of $\mathbb{R}^4$ be placed so that the least
angle between two of them is as large as possible? For each of the four numbers the main theorem
says which sets of $n$ lines are the best ones, how large their least angle is, and which pairs of
their lines have the least angle. For 7, 8 and 10 lines there is one best set up to orthogonal
transformations, and for 9 lines there are two. A set of lines through the origin is a set of points
of the real projective space of dimension three, and one with a large least angle is also called a
*projective code*.

The problem has a second form. The lines meet the unit sphere $S^3$ of $\mathbb{R}^4$ in $2n$
points. Around each of them take the spherical cap whose angular radius is half the least angle.
These caps have the same size, and no two of them overlap. So the problem also asks how large $2n$
equal caps on $S^3$ can be that do not overlap and that come in $n$ pairs with opposite centres.

[![The best packing of 7 lines: a rotating ball that shows the lines as points and diameters, and arcs that join the lines at the least angle.](7-Lines/Visualization/7-lines.svg)](7-Lines)

[![The best packing of 8 lines: a rotating torus with the 16 points where the lines meet the unit sphere, and curves that join the lines at the least angle.](8-Lines/Visualization/8-lines.svg)](8-Lines)

[![The two best packings of 9 lines: two rotating balls that show the lines as points and diameters, arcs that join the lines at the least angle, and the missing tenth line dashed.](9-Lines/Visualization/9-lines.svg)](9-Lines)

[![The best packing of 10 lines: a rotating ball that shows the lines as points and diameters, and arcs that join the lines at the least angle.](10-Lines/Visualization/10-lines.svg)](10-Lines)

The figures show the best packings of 7, 8, 9 and 10 lines. The sphere $S^3$ lies in a space of four
dimensions, so the figures show a part of it or a surface in it, and lengths are not true to scale.
For 7, 9 and 10 lines the half of $S^3$ in which the last coordinate is not negative is projected to
a ball: a line is drawn as the point of this half where it meets the sphere, or as a diameter of the
ball if its last coordinate is zero. For 8 lines the 16 points of $S^3$ lie on a torus, which is
drawn as a torus of revolution. In all figures curves join the lines at the least angle; we say that
these lines are *in contact*. Every case has its own folder; its figure and the number in the first
column of the following table lead to it. The table lists what is proved. In the last column sets of
lines that differ only by an orthogonal transformation count as one.

| Number of lines | Greatest least angle | Cosine of this angle | Pairs of lines at this angle | Best sets of lines |
| ---: | ---: | ---: | ---: | --- |
| [7](7-Lines) | 67.0213433082…° | $(\sqrt{17}-1)/8$ = 0.3903882032… | 18 | one: three pairwise orthogonal lines, and four further lines that have this angle with each of them and with each other |
| [8](8-Lines) | 65.5301994792…° | $\sqrt2-1$ = 0.4142135623… | 24 | one: four pairs of lines, where two lines have this angle exactly when they belong to different pairs |
| [9](9-Lines) | 64.2618766146…° | $(\sqrt{13}-1)/6$ = 0.4342585459… | 30 and 28 | two: the best set of 10 lines without one of the four diagonals of the cube (30 pairs), or without one of the six further lines (28 pairs) |
| [10](10-Lines) | 64.2618766146…° | $(\sqrt{13}-1)/6$ = 0.4342585459… | 36 | one: the four diagonals of a cube in a three-dimensional subspace, and six further lines |

Up to four lines can be pairwise orthogonal, and for five lines the lines through the vertices of a
regular simplex with centre $0$ are the best ones. The best packing of six lines was determined by
[Fickus, Jasper and Mixon](https://arxiv.org/abs/1707.01858). For 11 and 12 lines see
[Cohn, Gómez-Serrano, Kryvonos, Liehr and Taylor](https://hexagonmath.org/2611.01288v1).

Computer-assisted proofs of the four results in this repository are due to Lukas Liehr. The proofs
in Lean are based on them; the texts in the folders `AnalyticArguments` describe the differences.

## Preliminaries

A line through the origin is given by a unit vector $x$, and $-x$ gives the same line. A
*configuration* of $n$ lines is a family $Y=(y_0,\ldots,y_{n-1})$ of unit vectors of $\mathbb{R}^4$.
The angle between the lines of $x$ and $y$ is $\angle(x,y)=\arccos|\langle x,y\rangle|\in[0,\pi/2]$,
and the *least angle* of $Y$ is

```math
\theta(Y)=\min_{0\le i\lt j\le n-1}\angle(y_i,y_j).
```

Two configurations $Y$ and $Z$ are *congruent* if the lines of $Y$ arise from those of $Z$ by an
orthogonal transformation of $\mathbb{R}^4$ and a relabelling, that is, if there are an orthogonal
map $U$, a permutation $\sigma$ of the labels and signs $\varepsilon_i\in\lbrace1,-1\rbrace$ with
$y_i=\varepsilon_i\,U z_{\sigma(i)}$ for all $i$.

## Formalized theorems

**Theorem.** (a) Let $n\in\lbrace7,8,10\rbrace$. There is a configuration $X$ of $n$ lines with
$\theta(Y)\le\theta(X)$ for all configurations $Y$ of $n$ lines, and $\theta(Y)=\theta(X)$ holds if
and only if $Y$ is congruent to $X$.

(b) There are two configurations $X_1$ and $X_2$ of 9 lines that are not congruent, with
$\theta(Y)\le\theta(X_1)=\theta(X_2)$ for all configurations $Y$ of 9 lines, and
$\theta(Y)=\theta(X_1)$ holds if and only if $Y$ is congruent to $X_1$ or to $X_2$.

The least angles and the numbers of pairs of lines at these angles are those of the table above.

The four theorems `optimal_7_lines`, `optimal_8_lines`, `optimal_9_lines` and `optimal_10_lines` are
the Lean formulations, one for each number of lines. Each of them is stated in a file
`Showcase<n>.lean`, which contains all definitions that the statement uses and imports only Mathlib.
The definitions of the angles and of congruent configurations are the same in the four files, up to
the number of lines. The following ones are from [Showcase10.lean](10-Lines/Showcase10.lean).

```lean
abbrev Point := EuclideanSpace ℝ (Fin 4)

def IsConfiguration (Y : Fin 10 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

def leastAngle (Y : Fin 10 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

def IsContact (Y : Fin 10 → Point) (i j : Fin 10) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

def Congruent (Y Z : Fin 10 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 10)) (ε : Fin 10 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 10 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi
```

Here `Point` is the Euclidean space $\mathbb{R}^4$, a family `Y : Fin 10 → Point` has the members
`Y 0`, …, `Y 9`, `‖x‖` is the length and `inner ℝ x y` the inner product. `sInf S` is the greatest
lower bound of a set `S` of real numbers, here the smallest element of a finite set.
`Point ≃ₗᵢ[ℝ] Point` is the type of the orthogonal transformations of $\mathbb{R}^4$, and
`Equiv.Perm (Fin 10)` that of the permutations of the labels. `IsContact Y i j` says that the lines
`i` and `j` have the least angle, and `inDegrees` converts an angle from radians into degrees.

In the statements below `contacts` is the list of the pairs of lines at the least angle, which the
file gives in full, `!₂[x, y, z, w]` is the vector with the coordinates $(x,y,z,w)$, `a • v` is the
multiple of the vector `v` by the number `a`, and `![x₀, …]` is the family with these entries. The
folder `AnalyticArguments` of each case states its theorem in mathematical language and proves it.

### 7 lines

The last three lines are the first three coordinate axes. The first three coordinates of the four
other vectors point to the vertices of a regular tetrahedron.

```lean
def c : ℝ := (√17 - 1) / 8

def h : ℝ := √(1 - 3 * c ^ 2)

def X : Fin 7 → Point :=
  ![!₂[c, c, c, h],
    !₂[c, -c, -c, h],
    !₂[-c, c, -c, h],
    !₂[-c, -c, c, h],
    !₂[1, 0, 0, 0],
    !₂[0, 1, 0, 0],
    !₂[0, 0, 1, 0]]

theorem optimal_7_lines :
    IsUniqueMaximizer X ∧
    leastAngle X = Real.arccos ((√17 - 1) / 8) ∧
    67.0213433082 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 67.0213433083 ∧
    ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

### 8 lines

The lines form the four pairs with the labels $(0,1)$, $(2,3)$, $(4,5)$ and $(6,7)$.

```lean
def a : ℝ := √(2 - √2)

def b : ℝ := √(√2 - 1)

def X : Fin 8 → Point :=
  ![!₂[a, 0, b, 0],
    !₂[a, 0, -b, 0],
    !₂[a / √2, a / √2, 0, b],
    !₂[a / √2, a / √2, 0, -b],
    !₂[0, a, b, 0],
    !₂[0, a, -b, 0],
    !₂[-a / √2, a / √2, 0, b],
    !₂[-a / √2, a / √2, 0, -b]]

theorem optimal_8_lines :
    IsUniqueMaximizer X ∧
    leastAngle X = Real.arccos (√2 - 1) ∧
    65.5301994792 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 65.5301994793 ∧
    ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

### 9 lines

`IsMaximizer Z` says that no configuration of 9 lines has a greater least angle than `Z`. The
numbers `a`, `p` and `h` are those of the next section. The configurations `X₁` and `X₂` arise from
the 10 lines of the next section: in `X₁` the first diagonal of the cube is missing, and in `X₂` the
last one of the further lines.

```lean
def IsMaximizer (Z : Fin 9 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y → leastAngle Y ≤ leastAngle Z

def X₁ : Fin 9 → Point :=
  ![a • !₂[1, -1, -1, 0],
    a • !₂[-1, 1, -1, 0],
    a • !₂[-1, -1, 1, 0],
    !₂[p, 0, 0, h],
    !₂[-p, 0, 0, h],
    !₂[0, p, 0, h],
    !₂[0, -p, 0, h],
    !₂[0, 0, p, h],
    !₂[0, 0, -p, h]]

def X₂ : Fin 9 → Point :=
  ![a • !₂[1, 1, 1, 0],
    a • !₂[1, -1, -1, 0],
    a • !₂[-1, 1, -1, 0],
    a • !₂[-1, -1, 1, 0],
    !₂[p, 0, 0, h],
    !₂[-p, 0, 0, h],
    !₂[0, p, 0, h],
    !₂[0, -p, 0, h],
    !₂[0, 0, p, h]]

theorem optimal_9_lines :
    IsMaximizer X₁ ∧ IsMaximizer X₂ ∧ ¬ Congruent X₁ X₂ ∧
    (∀ Y, IsMaximizer Y ↔ Congruent Y X₁ ∨ Congruent Y X₂) ∧
    leastAngle X₁ = Real.arccos ((√13 - 1) / 6) ∧ leastAngle X₂ = leastAngle X₁ ∧
    64.2618766146 < inDegrees (leastAngle X₁) ∧ inDegrees (leastAngle X₁) < 64.2618766147 ∧
    (∀ i j, i < j → (IsContact X₁ i j ↔ (i, j) ∈ contacts₁)) ∧
    ∀ i j, i < j → (IsContact X₂ i j ↔ (i, j) ∈ contacts₂)
```

### 10 lines

The first four lines are the diagonals of a cube in the space of the first three coordinates. The
six further lines form three pairs, one for each axis of this space.

```lean
def c : ℝ := (√13 - 1) / 6

def a : ℝ := 1 / √3

def p : ℝ := √3 * c

def h : ℝ := √c

def X : Fin 10 → Point :=
  ![a • !₂[1, 1, 1, 0],
    a • !₂[1, -1, -1, 0],
    a • !₂[-1, 1, -1, 0],
    a • !₂[-1, -1, 1, 0],
    !₂[p, 0, 0, h],
    !₂[-p, 0, 0, h],
    !₂[0, p, 0, h],
    !₂[0, -p, 0, h],
    !₂[0, 0, p, h],
    !₂[0, 0, -p, h]]

theorem optimal_10_lines :
    IsUniqueMaximizer X ∧
    leastAngle X = Real.arccos ((√13 - 1) / 6) ∧
    64.2618766146 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 64.2618766147 ∧
    ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

<table><tr><td>

**Dependencies:** The proofs of the theorems `optimal_7_lines`, `optimal_8_lines`, `optimal_9_lines`
and `optimal_10_lines` in the files
[Showcase7_WithProofs.lean](7-Lines/Showcase7_WithProofs.lean),
[Showcase8_WithProofs.lean](8-Lines/Showcase8_WithProofs.lean),
[Showcase9_WithProofs.lean](9-Lines/Showcase9_WithProofs.lean) and
[Showcase10_WithProofs.lean](10-Lines/Showcase10_WithProofs.lean) compile and depend only on
`propext`, `Classical.choice` and `Quot.sound`, Lean's three standard axioms. They use neither
`native_decide` nor `sorry`.

</td></tr></table>

## Lean entry points

- `Showcase<n>.lean` in the folder of each case
  ([7](7-Lines/Showcase7.lean), [8](8-Lines/Showcase8.lean), [9](9-Lines/Showcase9.lean),
  [10](10-Lines/Showcase10.lean)): the definitions and the statement of the theorem, with `sorry` in
  place of the proof. Mathlib is its only import.
- `Showcase<n>_WithProofs.lean`
  ([7](7-Lines/Showcase7_WithProofs.lean), [8](8-Lines/Showcase8_WithProofs.lean),
  [9](9-Lines/Showcase9_WithProofs.lean), [10](10-Lines/Showcase10_WithProofs.lean)): the same
  definitions and the same statement with the complete proof, followed by a test of its axioms.
- `LeanCode/L<n>/Statement.lean` and `LeanCode/L<n>/Proof.lean` in the folder of each case: the
  theorem in the form of the library, with inner products in place of angles (`LinesR4.Lines7`, …,
  `LinesR4.Lines10`), and the end of its proof (`LinesR4.optimal7`, …, `LinesR4.optimal10`).
  [LinesR4/LeastAngle.lean](LeanCode/LinesR4/LeastAngle.lean) translates it into the statement of the
  showcase file.
- [LinesR4/Signs.lean](LeanCode/LinesR4/Signs.lean): the possible signs of the inner products of 7, 8
  and 9 lines, up to the numbering of the lines and the choice of the unit vectors, `LinesR4.Signs.cover7`,
  `LinesR4.Signs.cover8` and `LinesR4.Signs.cover9`.
- [LinesR4/RankTest.lean](LeanCode/LinesR4/RankTest.lean): the inequality for the inner products of
  vectors in $\mathbb{R}^4$ on which the search rests, `LinesR4.rank_ineq`.
  [LinesR4/TreeSound.lean](LeanCode/LinesR4/TreeSound.lean): the checker for the stored search is
  sound, `LinesR4.Tree.no_code`.
- [LinesR4/Contact.lean](LeanCode/LinesR4/Contact.lean): uniqueness in a neighbourhood of a best
  configuration, `LinesR4.LocalK.near_refG`.
- [LinesR4/Congruence.lean](LeanCode/LinesR4/Congruence.lean): from inner products back to vectors, and
  optimality from the uniqueness of the inner products, `LinesR4.optimal_of_unique`.
- [L10/Extension.lean](10-Lines/LeanCode/L10/Extension.lean): the theorem for 10 lines from the one for
  9 lines, `LinesR4.ten_of_nine`.
- `comparator.json` in the folder of each case: Comparator configuration for the theorem and its
  definitions in the two showcase files.

The file `LeanCode/README.md` in the folder of each case lists the modules of its proof with their
main theorems, and [LeanCode/README.md](LeanCode/README.md) describes the common libraries.

## Repository layout

| Path | Contents |
| --- | --- |
| [7-Lines](7-Lines), [8-Lines](8-Lines), [9-Lines](9-Lines), [10-Lines](10-Lines) | One folder for each number of lines. |
| [LeanCode](LeanCode) | The definitions, the checkers and the theorems that are common to all cases: 43 modules in the libraries `LinesR4`, `CAP` and `CAPNumeral`. The last two are a part of Lukas Liehr's library Lean4CAP. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lean project, the revision of Mathlib and the version of Lean. |

The folder of each case has the same structure:

| Path | Contents |
| --- | --- |
| `README.md` | The theorem and its statement in Lean. |
| `Showcase<n>.lean` | The statement of the theorem, with all definitions that it uses. It imports only Mathlib and has `sorry` in place of the proof. |
| `Showcase<n>_WithProofs.lean` | The same statement with its proof. |
| `comparator.json` | Comparator configuration for the theorem and its definitions. |
| `AnalyticArguments` | The proof in mathematical language, as TeX and PDF. |
| `LeanCode` | The Lean modules of the case. They contain the data of the certificates. |
| `Visualization` | The figure, and the program that writes it. |

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](lake-manifest.json). The following commands compile the showcase files with
everything that they import:

```sh
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning
```

One case can be built alone. For 9 lines the commands are

```sh
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase9 Showcase9_WithProofs
```

The case of 10 lines uses the theorem for 9 lines and builds its modules as well. Each file
`Showcase<n>.lean` produces one expected `sorry` warning.
