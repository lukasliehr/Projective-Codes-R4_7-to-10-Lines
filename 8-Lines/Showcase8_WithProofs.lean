import Mathlib
import LinesR4.LeastAngle
import LinesR4.Degrees
import L8.Proof

/-!
# The optimal packing of 8 lines in four-dimensional space

How should `n` lines through the origin of `ℝ⁴` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 8`: the best configuration
consists of four pairs of lines, and two lines of different pairs always have the least angle. It
is unique up to orthogonal transformations and relabelling of the lines, and its least angle is
`arccos (√2 - 1) = 65.5301994792…°` (`optimal_8_lines`).

The definitions and the statement are the same as in `Showcase8.lean`. The proof uses the theorem
`LinesR4.optimal8` of the library, which says the same in terms of inner products;
`LinesR4.LeastAngle` translates it into angles.
-/

noncomputable section

namespace Lines8

/-! ## Lines and their least angle -/

/-- Four-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 4)

/-- Eight lines through the origin, given by eight unit vectors. The lines have the labels
`0, …, 7`, and `Y i` is a unit vector on the line with the label `i`. The vector `-Y i` gives the
same line. -/
def IsConfiguration (Y : Fin 8 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The angle between the lines through the unit vectors `x` and `y`, in radians. It lies between
`0` and `π / 2`. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ⁴`. -/
def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

/-- The least angle of a configuration: the smallest of the angles between two lines with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastAngle (Y : Fin 8 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

/-- The angle between the lines `i` and `j` is the least angle of the configuration. -/
def IsContact (Y : Fin 8 → Point) (i j : Fin 8) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

/-- The lines of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. The unit vector on each line can be chosen in two ways, and `ε i` compares the
choices. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ⁴` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 8)` is the type of the permutations
of the labels `0, …, 7`. -/
def Congruent (Y Z : Fin 8 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 8)) (ε : Fin 8 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least angle, and the configurations with the
same least angle are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 8 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The eight lines -/

/-- The length of the part of each vector in the plane of the first two coordinates. -/
def a : ℝ := √(2 - √2)

/-- The length of the part of each vector in the plane of the last two coordinates. We have
`a² + b² = 1`. -/
def b : ℝ := √(√2 - 1)

/-- The best configuration: four pairs of lines. In the plane of the first two coordinates the pairs
point in the directions of the angles `0°`, `45°`, `90°` and `135°`. In the plane of the last two
coordinates the two vectors of a pair point in opposite directions, on the first axis for the first
and the third pair, on the second axis for the other two pairs. Here `!₂[x, y, z, w]` is the
Euclidean vector with coordinates `(x, y, z, w)`, and `![x₀, …, x₇]` is the family with the entries
`x₀, …, x₇`. -/
def X : Fin 8 → Point :=
  ![!₂[a, 0, b, 0],
    !₂[a, 0, -b, 0],
    !₂[a / √2, a / √2, 0, b],
    !₂[a / √2, a / √2, 0, -b],
    !₂[0, a, b, 0],
    !₂[0, a, -b, 0],
    !₂[-a / √2, a / √2, 0, b],
    !₂[-a / √2, a / √2, 0, -b]]

/-- The 24 pairs of labels of lines at the least angle, each with the smaller label first: all
pairs of lines that belong to different pairs among `(0, 1)`, `(2, 3)`, `(4, 5)`, `(6, 7)`. -/
def contacts : List (Fin 8 × Fin 8) :=
  [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
   (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 6), (4, 7),
   (5, 6), (5, 7)]

/-! ## The main theorem -/

/-- **The optimal packing of 8 lines in `ℝ⁴`.** The eight lines `X` have the following properties.

* No 8 lines have a greater least angle than `X`, and 8 lines `Y` have the same least angle
  exactly when they arise from `X` by an orthogonal transformation and a relabelling of the lines.
* The least angle of `X` is `arccos (√2 - 1)`.
* This angle has `65.5301994792…` degrees.
* Two lines of `X` have the least angle exactly when their pair of labels is in the list
  `contacts` of 24 pairs. -/
theorem optimal_8_lines :
    IsUniqueMaximizer X ∧
    leastAngle X = Real.arccos (√2 - 1) ∧
    65.5301994792 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 65.5301994793 ∧
    ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  -- the theorem of the library in terms of inner products, for the same lines
  have same : X = LinesR4.lines8 := by
    simp only [X, LinesR4.lines8, neg_div]
    rfl
  obtain ⟨packing, best⟩ := LinesR4.optimal8
  rw [← same] at packing best
  -- the least angle of `X` is `arccos c`, and the same holds for congruent lines
  obtain ⟨h0, h1, least⟩ := LinesR4.LeastAngle.least_eq packing
  replace least : leastAngle X = Real.arccos (√2 - 1) := least
  have maximal : ∀ Y, IsConfiguration Y →
      leastAngle Y ≤ leastAngle X ∧ (leastAngle Y = leastAngle X ↔ Congruent Y X) := fun Y hY =>
    LinesR4.LeastAngle.greatest packing (Good := fun Z => Congruent Z X)
      (fun Z hZ => (best Z hZ).2)
      (fun Z h => (LinesR4.LeastAngle.least_congruent (X := X) (Y := Z) h).trans least) hY
  -- the pairs of lines at the least angle
  have table : ∀ i j : Fin 8, i < j → (LinesR4.S8 i j ≠ 0 ↔ (i, j) ∈ contacts) := by
    decide +kernel
  have gram : LinesR4.gramE X = LinesR4.refG LinesR4.P8 LinesR4.Q8 (√2 - 1) :=
    same ▸ LinesR4.gram8
  -- decimals of the angle
  have root : (1.414213562373095048 : ℝ) ≤ √2 ∧ √2 ≤ 1.414213562373095049 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have lower : (0.41421356237309504 : ℝ) ≤ (√2 - 1) := by linarith [root.1]
  have upper : (√2 - 1) ≤ 0.41421356237309505 := by linarith [root.2]
  have degrees := LinesR4.degrees_between (d₁ := 65.5301994792) (d₂ := 65.5301994793)
    (r₁ := 1.143717740400713417) (r₂ := 1.143717740402458745) lower upper
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [LinesR4.cosSum]) (by norm_num [LinesR4.cosSum])
  refine ⟨⟨packing.1, maximal⟩, least, ?_, ?_, fun i j h => ?_⟩
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [← table i j h, ← LinesR4.LeastAngle.abs_inner_iff gram LinesR4.tab8
      (by linarith) (by linarith) h.ne, IsContact, least]
    exact LinesR4.LeastAngle.angle_eq_iff h0 h1 (packing.1 i) (packing.1 j)

end Lines8

end

#print axioms Lines8.optimal_8_lines
