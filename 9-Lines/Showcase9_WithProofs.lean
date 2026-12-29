import Mathlib
import LinesR4.LeastAngle
import LinesR4.Degrees
import L9.Proof

/-!
# The optimal packings of 9 lines in four-dimensional space

How should `n` lines through the origin of `ℝ⁴` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 9`: there are exactly two best
configurations up to orthogonal transformations and relabelling of the lines. Both arise from the
best configuration of 10 lines, which consists of the four diagonals of a cube and of six further
lines: in the first one a diagonal is missing, and in the second one a further line. The least
angle is `arccos ((√13 - 1) / 6) = 64.2618766146…°`, the same as for 10 lines (`optimal_9_lines`).

The definitions and the statement are the same as in `Showcase9.lean`. The proof uses the theorem
`LinesR4.optimal9` of the library, which says the same in terms of inner products;
`LinesR4.LeastAngle` translates it into angles.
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
  -- the theorem of the library in terms of inner products, for the same lines
  have same₁ : X₁ = LinesR4.lines9T := by
    funext i; ext k
    fin_cases i <;> fin_cases k <;> simp [X₁, LinesR4.lines9T, LinesR4.lines10, LinesR4.c9, a, p, h, c]
  have same₂ : X₂ = LinesR4.lines9A := by
    funext i; ext k
    fin_cases i <;> fin_cases k <;> simp [X₂, LinesR4.lines9A, LinesR4.lines10, LinesR4.c9, a, p, h, c]
  obtain ⟨packing₁, packing₂, different, best⟩ := LinesR4.optimal9
  rw [← same₁, ← same₂] at different best
  rw [← same₁] at packing₁
  rw [← same₂] at packing₂
  -- the least angle of `X₁` and `X₂` is `arccos c`, and the same holds for congruent lines
  obtain ⟨h0, h1, least₁⟩ := LinesR4.LeastAngle.least_eq packing₁
  replace least₁ : leastAngle X₁ = Real.arccos ((√13 - 1) / 6) := least₁
  have least₂ : leastAngle X₂ = Real.arccos ((√13 - 1) / 6) := (LinesR4.LeastAngle.least_eq packing₂).2.2
  have congruent : ∀ Y, Congruent Y X₁ ∨ Congruent Y X₂ →
      IsConfiguration Y ∧ leastAngle Y = Real.arccos ((√13 - 1) / 6) := by
    rintro Y (h | h)
    · exact ⟨LinesR4.LeastAngle.areLines_congruent (X := X₁) (Y := Y) h packing₁.1,
        (LinesR4.LeastAngle.least_congruent (X := X₁) (Y := Y) h).trans least₁⟩
    · exact ⟨LinesR4.LeastAngle.areLines_congruent (X := X₂) (Y := Y) h packing₂.1,
        (LinesR4.LeastAngle.least_congruent (X := X₂) (Y := Y) h).trans least₂⟩
  have maximal : ∀ Y, IsConfiguration Y → leastAngle Y ≤ leastAngle X₁ ∧
      (leastAngle Y = leastAngle X₁ ↔ Congruent Y X₁ ∨ Congruent Y X₂) := fun Y hY =>
    LinesR4.LeastAngle.greatest packing₁ (Good := fun Z => Congruent Z X₁ ∨ Congruent Z X₂)
      (fun Z hZ => (best Z hZ).2) (fun Z h => (congruent Z h).2) hY
  -- the pairs of lines at the least angle
  have table₁ : ∀ i j : Fin 9, i < j → (LinesR4.S9T i j ≠ 0 ↔ (i, j) ∈ contacts₁) := by
    decide +kernel
  have table₂ : ∀ i j : Fin 9, i < j → (LinesR4.S9A i j ≠ 0 ↔ (i, j) ∈ contacts₂) := by
    decide +kernel
  have gram₁ : LinesR4.gramE X₁ = LinesR4.refG LinesR4.P9T LinesR4.Q9T ((√13 - 1) / 6) :=
    same₁ ▸ LinesR4.gram9T
  have gram₂ : LinesR4.gramE X₂ = LinesR4.refG LinesR4.P9A LinesR4.Q9A ((√13 - 1) / 6) :=
    same₂ ▸ LinesR4.gram9A
  -- decimals of the angle
  have root : (3.605551275463989293 : ℝ) ≤ √13 ∧ √13 ≤ 3.605551275463989294 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have lower : (0.43425854591066488 : ℝ) ≤ ((√13 - 1) / 6) := by linarith [root.1]
  have upper : ((√13 - 1) / 6) ≤ 0.43425854591066489 := by linarith [root.2]
  have degrees := LinesR4.degrees_between (d₁ := 64.2618766146) (d₂ := 64.2618766147)
    (r₁ := 1.121581330435117183) (r₂ := 1.121581330436862511) lower upper
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [LinesR4.cosSum]) (by norm_num [LinesR4.cosSum])
  refine ⟨⟨packing₁.1, fun Y hY => (maximal Y hY).1⟩,
    ⟨packing₂.1, fun Y hY => (maximal Y hY).1.trans (least₁.trans least₂.symm).le⟩,
    fun h => different (LinesR4.Congruent.symm h), fun Y => ⟨fun h => ?_, fun h => ?_⟩,
    least₁, least₂.trans least₁.symm, ?_, ?_, fun i j h => ?_, fun i j h => ?_⟩
  · exact (maximal Y h.1).2.1 (le_antisymm (maximal Y h.1).1 (h.2 X₁ packing₁.1))
  · obtain ⟨hY, e⟩ := congruent Y h
    exact ⟨hY, fun Z hZ => (maximal Z hZ).1.trans (least₁.trans e.symm).le⟩
  · rw [least₁]; exact degrees.1
  · rw [least₁]; exact degrees.2
  · rw [← table₁ i j h, ← LinesR4.LeastAngle.abs_inner_iff gram₁ LinesR4.tab9T
      (by linarith) (by linarith) h.ne, IsContact, least₁]
    exact LinesR4.LeastAngle.angle_eq_iff h0 h1 (packing₁.1 i) (packing₁.1 j)
  · rw [← table₂ i j h, ← LinesR4.LeastAngle.abs_inner_iff gram₂ LinesR4.tab9A
      (by linarith) (by linarith) h.ne, IsContact, least₂]
    exact LinesR4.LeastAngle.angle_eq_iff h0 h1 (packing₂.1 i) (packing₂.1 j)

end Lines9

end

#print axioms Lines9.optimal_9_lines
