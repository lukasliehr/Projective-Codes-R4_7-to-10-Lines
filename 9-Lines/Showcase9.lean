import Mathlib

/-!
# The optimal packings of 9 lines in four-dimensional space

How should `n` lines through the origin of `ℝ⁴` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 9`: there are exactly two best
configurations up to orthogonal transformations and relabelling of the lines. Both arise from the
best configuration of 10 lines, which consists of the four diagonals of a cube and of six further
lines: in the first one a diagonal is missing, and in the second one a further line. The least
angle is `arccos ((√13 - 1) / 6) = 64.2618766146…°`, the same as for 10 lines (`optimal_9_lines`).

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase9_WithProofs.lean`.
-/

noncomputable section

namespace Lines9

/-! ## Lines and their least angle -/

/-- Four-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 4)

/-- Nine lines through the origin, given by nine unit vectors. The lines have the labels
`0, …, 8`, and `Y i` is a unit vector on the line with the label `i`. The vector `-Y i` gives the
same line. -/
def IsConfiguration (Y : Fin 9 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The angle between the lines through the unit vectors `x` and `y`, in radians. It lies between
`0` and `π / 2`. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ⁴`. -/
def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

/-- The least angle of a configuration: the smallest of the angles between two lines with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastAngle (Y : Fin 9 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

/-- The angle between the lines `i` and `j` is the least angle of the configuration. -/
def IsContact (Y : Fin 9 → Point) (i j : Fin 9) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

/-- The lines of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. The unit vector on each line can be chosen in two ways, and `ε i` compares the
choices. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ⁴` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 9)` is the type of the permutations
of the labels `0, …, 8`. -/
def Congruent (Y Z : Fin 9 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 9)) (ε : Fin 9 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least angle. -/
def IsMaximizer (Z : Fin 9 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y → leastAngle Y ≤ leastAngle Z

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The two configurations -/

/-- The cosine of the least angle. It is the positive solution of `3 c² + c = 1`. -/
def c : ℝ := (√13 - 1) / 6

/-- The factor that gives the vectors `(±1, ±1, ±1, 0)` the length 1. -/
def a : ℝ := 1 / √3

/-- The length of the first part of the further lines, along one of the first three axes. -/
def p : ℝ := √3 * c

/-- The last coordinate of the further lines. We have `p² + h² = 1`. -/
def h : ℝ := √c

/-- The first configuration: three of the four diagonals of a cube in the space of the first three
coordinates (labels 0 to 2), and six further lines, which form three pairs, one for each of the
first three coordinate axes (labels 3 to 8).
Here `!₂[x, y, z, w]` is the Euclidean vector with coordinates `(x, y, z, w)`, `a • v` is the
multiple of the vector `v` by the number `a`, and `![x₀, …, x₈]` is the family with the entries
`x₀, …, x₈`. -/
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

/-- The second configuration: all four diagonals of the cube (labels 0 to 3), and five of the six
further lines (labels 4 to 8). -/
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

/-- The 30 pairs of labels of lines at the least angle in the first configuration, each with the
smaller label first: every diagonal with every further line, and the further lines that belong to
different axes. -/
def contacts₁ : List (Fin 9 × Fin 9) :=
  [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
   (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8),
   (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)]

/-- The 28 pairs of labels of lines at the least angle in the second configuration, each with the
smaller label first. -/
def contacts₂ : List (Fin 9 × Fin 9) :=
  [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4),
   (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7),
   (4, 8), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)]

/-! ## The main theorem -/

/-- **The optimal packings of 9 lines in `ℝ⁴`.** The two configurations `X₁` and `X₂` have the
following properties.

* No 9 lines have a greater least angle than `X₁`, and none have a greater least angle than `X₂`.
* `X₁` and `X₂` do not arise from each other by an orthogonal transformation and a relabelling of
  the lines.
* The configurations with the greatest possible least angle are exactly those that arise from `X₁`
  or from `X₂` by an orthogonal transformation and a relabelling of the lines.
* The least angle of `X₁` and of `X₂` is `arccos ((√13 - 1) / 6)`.
* This angle has `64.2618766146…` degrees.
* Two lines of `X₁` have the least angle exactly when their pair of labels is in the list
  `contacts₁` of 30 pairs, and two lines of `X₂` exactly when it is in the list `contacts₂` of
  28 pairs. -/
theorem optimal_9_lines :
    IsMaximizer X₁ ∧ IsMaximizer X₂ ∧ ¬ Congruent X₁ X₂ ∧
    (∀ Y, IsMaximizer Y ↔ Congruent Y X₁ ∨ Congruent Y X₂) ∧
    leastAngle X₁ = Real.arccos ((√13 - 1) / 6) ∧ leastAngle X₂ = leastAngle X₁ ∧
    64.2618766146 < inDegrees (leastAngle X₁) ∧ inDegrees (leastAngle X₁) < 64.2618766147 ∧
    (∀ i j, i < j → (IsContact X₁ i j ↔ (i, j) ∈ contacts₁)) ∧
    ∀ i j, i < j → (IsContact X₂ i j ↔ (i, j) ∈ contacts₂) := by
  sorry

end Lines9
