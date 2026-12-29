import Mathlib

/-!
# The optimal packing of 10 lines in four-dimensional space

How should `n` lines through the origin of `ℝ⁴` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 10`: the four diagonals of a
cube in a three-dimensional subspace, together with six further lines, are the best configuration.
It is unique up to orthogonal transformations and relabelling of the lines, and its least angle is
`arccos ((√13 - 1) / 6) = 64.2618766146…°` (`optimal_10_lines`).

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase10_WithProofs.lean`.
-/

noncomputable section

namespace Lines10

/-! ## Lines and their least angle -/

/-- Four-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 4)

/-- Ten lines through the origin, given by ten unit vectors. The lines have the labels
`0, …, 9`, and `Y i` is a unit vector on the line with the label `i`. The vector `-Y i` gives the
same line. -/
def IsConfiguration (Y : Fin 10 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The angle between the lines through the unit vectors `x` and `y`, in radians. It lies between
`0` and `π / 2`. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ⁴`. -/
def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

/-- The least angle of a configuration: the smallest of the angles between two lines with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastAngle (Y : Fin 10 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

/-- The angle between the lines `i` and `j` is the least angle of the configuration. -/
def IsContact (Y : Fin 10 → Point) (i j : Fin 10) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

/-- The lines of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. The unit vector on each line can be chosen in two ways, and `ε i` compares the
choices. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ⁴` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 10)` is the type of the permutations
of the labels `0, …, 9`. -/
def Congruent (Y Z : Fin 10 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 10)) (ε : Fin 10 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least angle, and the configurations with the
same least angle are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 10 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The ten lines -/

/-- The cosine of the least angle. It is the positive solution of `3 c² + c = 1`. -/
def c : ℝ := (√13 - 1) / 6

/-- The factor that gives the vectors `(±1, ±1, ±1, 0)` the length 1. -/
def a : ℝ := 1 / √3

/-- The length of the first part of the further lines, along one of the first three axes. -/
def p : ℝ := √3 * c

/-- The last coordinate of the further lines. We have `p² + h² = 1`. -/
def h : ℝ := √c

/-- The best configuration: the four diagonals of a cube in the space of the first three coordinates
(labels 0 to 3), and six further lines, which form three pairs, one for each of the first three
coordinate axes (labels 4 to 9).
Here `!₂[x, y, z, w]` is the Euclidean vector with coordinates `(x, y, z, w)`, `a • v` is the
multiple of the vector `v` by the number `a`, and `![x₀, …, x₉]` is the family with the entries
`x₀, …, x₉`. -/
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

/-- The 36 pairs of labels of lines at the least angle, each with the smaller label first: every
diagonal with every further line, and the further lines that belong to different axes. -/
def contacts : List (Fin 10 × Fin 10) :=
  [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8),
   (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7),
   (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9), (5, 6), (5, 7), (5, 8), (5, 9), (6, 8),
   (6, 9), (7, 8), (7, 9)]

/-! ## The main theorem -/

/-- **The optimal packing of 10 lines in `ℝ⁴`.** The ten lines `X` have the following properties.

* No 10 lines have a greater least angle than `X`, and 10 lines `Y` have the same least angle
  exactly when they arise from `X` by an orthogonal transformation and a relabelling of the lines.
* The least angle of `X` is `arccos ((√13 - 1) / 6)`.
* This angle has `64.2618766146…` degrees.
* Two lines of `X` have the least angle exactly when their pair of labels is in the list
  `contacts` of 36 pairs. -/
theorem optimal_10_lines :
    IsUniqueMaximizer X ∧
    leastAngle X = Real.arccos ((√13 - 1) / 6) ∧
    64.2618766146 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 64.2618766147 ∧
    ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  sorry

end Lines10
