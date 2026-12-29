import Mathlib

/-!
# The optimal packing of 7 lines in four-dimensional space

How should `n` lines through the origin of `ℝ⁴` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 7`: three lines are pairwise
orthogonal, and the other four have the same angle with each of them and with each other. This
configuration is unique up to orthogonal transformations and relabelling of the lines, and its
least angle is `arccos ((√17 - 1) / 8) = 67.0213433082…°` (`optimal_7_lines`).

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase7_WithProofs.lean`.
-/

noncomputable section

namespace Lines7

/-! ## Lines and their least angle -/

/-- Four-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 4)

/-- Seven lines through the origin, given by seven unit vectors. The lines have the labels
`0, …, 6`, and `Y i` is a unit vector on the line with the label `i`. The vector `-Y i` gives the
same line. -/
def IsConfiguration (Y : Fin 7 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The angle between the lines through the unit vectors `x` and `y`, in radians. It lies between
`0` and `π / 2`. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ⁴`. -/
def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

/-- The least angle of a configuration: the smallest of the angles between two lines with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastAngle (Y : Fin 7 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

/-- The angle between the lines `i` and `j` is the least angle of the configuration. -/
def IsContact (Y : Fin 7 → Point) (i j : Fin 7) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

/-- The lines of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. The unit vector on each line can be chosen in two ways, and `ε i` compares the
choices. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ⁴` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 7)` is the type of the permutations
of the labels `0, …, 6`. -/
def Congruent (Y Z : Fin 7 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least angle, and the configurations with the
same least angle are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 7 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The seven lines -/

/-- The cosine of the least angle. It is the positive solution of `4 c² + c = 1`. -/
def c : ℝ := (√17 - 1) / 8

/-- The last coordinate of the first four vectors, which gives them the length 1. -/
def h : ℝ := √(1 - 3 * c ^ 2)

/-- The best configuration: four lines whose first three coordinates point to the vertices of a
regular tetrahedron (labels 0 to 3), and the first three coordinate axes (labels 4 to 6). Here
`!₂[x, y, z, w]` is the Euclidean vector with coordinates `(x, y, z, w)`, and `![x₀, …, x₆]` is the
family with the entries `x₀, …, x₆`. -/
def X : Fin 7 → Point :=
  ![!₂[c, c, c, h],
    !₂[c, -c, -c, h],
    !₂[-c, c, -c, h],
    !₂[-c, -c, c, h],
    !₂[1, 0, 0, 0],
    !₂[0, 1, 0, 0],
    !₂[0, 0, 1, 0]]

/-- The 18 pairs of labels of lines at the least angle, each with the smaller label first: all
pairs except for the three pairs of coordinate axes, which are orthogonal. -/
def contacts : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
   (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)]

/-! ## The main theorem -/

/-- **The optimal packing of 7 lines in `ℝ⁴`.** The seven lines `X` have the following properties.

* No 7 lines have a greater least angle than `X`, and 7 lines `Y` have the same least angle
  exactly when they arise from `X` by an orthogonal transformation and a relabelling of the lines.
* The least angle of `X` is `arccos ((√17 - 1) / 8)`.
* This angle has `67.0213433082…` degrees.
* Two lines of `X` have the least angle exactly when their pair of labels is in the list
  `contacts` of 18 pairs. -/
theorem optimal_7_lines :
    IsUniqueMaximizer X ∧
    leastAngle X = Real.arccos ((√17 - 1) / 8) ∧
    67.0213433082 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 67.0213433083 ∧
    ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  sorry

end Lines7
