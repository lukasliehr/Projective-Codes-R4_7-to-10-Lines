import Mathlib
import LinesR4.LeastAngle
import LinesR4.Degrees
import L7.Proof

/-!
# The optimal packing of 7 lines in four-dimensional space

How should `n` lines through the origin of `ℝ⁴` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 7`: three lines are pairwise
orthogonal, and the other four have the same angle with each of them and with each other. This
configuration is unique up to orthogonal transformations and relabelling of the lines, and its
least angle is `arccos ((√17 - 1) / 8) = 67.0213433082…°` (`optimal_7_lines`).

The definitions and the statement are the same as in `Showcase7.lean`. The proof uses the theorem
`LinesR4.optimal7` of the library, which says the same in terms of inner products;
`LinesR4.LeastAngle` translates it into angles.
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
  -- the theorem of the library in terms of inner products, for the same lines
  have same : X = LinesR4.lines7 := rfl
  obtain ⟨packing, best⟩ := LinesR4.optimal7
  rw [← same] at packing best
  -- the least angle of `X` is `arccos c`, and the same holds for congruent lines
  obtain ⟨h0, h1, least⟩ := LinesR4.LeastAngle.least_eq packing
  replace least : leastAngle X = Real.arccos ((√17 - 1) / 8) := least
  have maximal : ∀ Y, IsConfiguration Y →
      leastAngle Y ≤ leastAngle X ∧ (leastAngle Y = leastAngle X ↔ Congruent Y X) := fun Y hY =>
    LinesR4.LeastAngle.greatest packing (Good := fun Z => Congruent Z X)
      (fun Z hZ => (best Z hZ).2)
      (fun Z h => (LinesR4.LeastAngle.least_congruent (X := X) (Y := Z) h).trans least) hY
  -- the pairs of lines at the least angle
  have table : ∀ i j : Fin 7, i < j → (LinesR4.S7 i j ≠ 0 ↔ (i, j) ∈ contacts) := by
    decide +kernel
  have gram : LinesR4.gramE X = LinesR4.refG LinesR4.P7 LinesR4.Q7 ((√17 - 1) / 8) :=
    same ▸ LinesR4.gram7
  -- decimals of the angle
  have root : (4.123105625617660549 : ℝ) ≤ √17 ∧ √17 ≤ 4.123105625617660550 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have lower : (0.39038820320220756 : ℝ) ≤ ((√17 - 1) / 8) := by linarith [root.1]
  have upper : ((√17 - 1) / 8) ≤ 0.39038820320220757 := by linarith [root.2]
  have degrees := LinesR4.degrees_between (d₁ := 67.0213433082) (d₂ := 67.0213433083)
    (r₁ := 1.169743109837558721) (r₂ := 1.169743109839304050) lower upper
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [LinesR4.cosSum]) (by norm_num [LinesR4.cosSum])
  refine ⟨⟨packing.1, maximal⟩, least, ?_, ?_, fun i j h => ?_⟩
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [← table i j h, ← LinesR4.LeastAngle.abs_inner_iff gram LinesR4.tab7
      (by linarith) (by linarith) h.ne, IsContact, least]
    exact LinesR4.LeastAngle.angle_eq_iff h0 h1 (packing.1 i) (packing.1 j)

end Lines7

end

#print axioms Lines7.optimal_7_lines
