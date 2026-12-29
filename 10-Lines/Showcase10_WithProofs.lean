import Mathlib
import LinesR4.LeastAngle
import LinesR4.Degrees
import L10.Proof

/-!
# The optimal packing of 10 lines in four-dimensional space

How should `n` lines through the origin of `ℝ⁴` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 10`: the four diagonals of a
cube in a three-dimensional subspace, together with six further lines, are the best configuration.
It is unique up to orthogonal transformations and relabelling of the lines, and its least angle is
`arccos ((√13 - 1) / 6) = 64.2618766146…°` (`optimal_10_lines`).

The definitions and the statement are the same as in `Showcase10.lean`. The proof uses the theorem
`LinesR4.optimal10` of the library, which says the same in terms of inner products;
`LinesR4.LeastAngle` translates it into angles.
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
  -- the theorem of the library in terms of inner products, for the same lines
  have same : X = LinesR4.lines10 := by
    funext i; ext k
    fin_cases i <;> fin_cases k <;> simp [X, LinesR4.lines10, LinesR4.c9, a, p, h, c]
  obtain ⟨packing, best⟩ := LinesR4.optimal10
  rw [← same] at packing best
  -- the least angle of `X` is `arccos c`, and the same holds for congruent lines
  obtain ⟨h0, h1, least⟩ := LinesR4.LeastAngle.least_eq packing
  replace least : leastAngle X = Real.arccos ((√13 - 1) / 6) := least
  have maximal : ∀ Y, IsConfiguration Y →
      leastAngle Y ≤ leastAngle X ∧ (leastAngle Y = leastAngle X ↔ Congruent Y X) := fun Y hY =>
    LinesR4.LeastAngle.greatest packing (Good := fun Z => Congruent Z X)
      (fun Z hZ => (best Z hZ).2)
      (fun Z h => (LinesR4.LeastAngle.least_congruent (X := X) (Y := Z) h).trans least) hY
  -- the pairs of lines at the least angle
  have table : ∀ i j : Fin 10, i < j → (LinesR4.S10 i j ≠ 0 ↔ (i, j) ∈ contacts) := by
    decide +kernel
  have gram : LinesR4.gramE X = LinesR4.refG LinesR4.P10 LinesR4.Q10 ((√13 - 1) / 6) :=
    same ▸ LinesR4.gram10
  -- decimals of the angle
  have root : (3.605551275463989293 : ℝ) ≤ √13 ∧ √13 ≤ 3.605551275463989294 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have lower : (0.43425854591066488 : ℝ) ≤ ((√13 - 1) / 6) := by linarith [root.1]
  have upper : ((√13 - 1) / 6) ≤ 0.43425854591066489 := by linarith [root.2]
  have degrees := LinesR4.degrees_between (d₁ := 64.2618766146) (d₂ := 64.2618766147)
    (r₁ := 1.121581330435117183) (r₂ := 1.121581330436862511) lower upper
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [LinesR4.cosSum]) (by norm_num [LinesR4.cosSum])
  refine ⟨⟨packing.1, maximal⟩, least, ?_, ?_, fun i j h => ?_⟩
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [← table i j h, ← LinesR4.LeastAngle.abs_inner_iff gram LinesR4.tab10
      (by linarith) (by linarith) h.ne, IsContact, least]
    exact LinesR4.LeastAngle.angle_eq_iff h0 h1 (packing.1 i) (packing.1 j)

end Lines10

end

#print axioms Lines10.optimal_10_lines
