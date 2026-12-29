import LinesR4.Congruence

/-!
# From inner products to the least angle between lines

The proofs of this repository work with inner products: `CoherenceLE X c` says that `|⟪X i, X j⟫| ≤ c` for `i ≠ j`. The main theorems are stated with the
angles `arccos |⟪X i, X j⟫|` between the lines through the unit vectors `X i`. This module contains the translation, for every number `n` of lines:

* `le_least_iff`: `|⟪X i, X j⟫| ≤ c` for all `i ≠ j` if and only if the least angle is at least `arccos c`;
* `least_eq`: if in addition the value `c` occurs, the least angle is equal to `arccos c`;
* `least_congruent`: congruent families of lines have the same least angle;
* `greatest`: the lines with the greatest least angle;
* `abs_inner_iff`: the pairs of lines at the least angle, read from the integer tables of `LinesR4.Table`.
-/

noncomputable section
namespace LinesR4.LeastAngle
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- the angle between the lines through the unit vectors `x` and `y`, in radians -/
def angle (x y : E4) : ℝ := Real.arccos |inner ℝ x y|

/-- the least angle between two different lines of `Y` -/
def least (Y : Fin n → E4) : ℝ := sInf {d | ∃ i j, i ≠ j ∧ d = angle (Y i) (Y j)}

theorem abs_mem {x y : E4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : -1 ≤ |⟪x, y⟫| ∧ |⟪x, y⟫| ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at h
  exact ⟨by linarith [abs_nonneg ⟪x, y⟫], h⟩

theorem finite_angle (Y : Fin n → E4) : {d | ∃ i j, i ≠ j ∧ d = angle (Y i) (Y j)}.Finite :=
  (Set.finite_range fun p : Fin n × Fin n => angle (Y p.1) (Y p.2)).subset fun _ ⟨i, j, _, h⟩ => ⟨(i, j), h.symm⟩

/-- the least angle is at most every angle -/
theorem least_le (Y : Fin n → E4) {i j : Fin n} (h : i ≠ j) : least Y ≤ angle (Y i) (Y j) :=
  csInf_le (finite_angle Y).bddBelow ⟨i, j, h, rfl⟩

/-- the least angle is the angle of some pair -/
theorem least_attained (Y : Fin n → E4) {a b : Fin n} (h : a ≠ b) : ∃ i j, i ≠ j ∧ least Y = angle (Y i) (Y j) :=
  Set.Nonempty.csInf_mem (s := {d | ∃ i j, i ≠ j ∧ d = angle (Y i) (Y j)}) ⟨angle (Y a) (Y b), a, b, h, rfl⟩ (finite_angle Y)

/-- `angle x y ≥ arccos c` means `|⟪x, y⟫| ≤ c` -/
theorem le_angle_iff {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {x y : E4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : Real.arccos c ≤ angle x y ↔ |⟪x, y⟫| ≤ c := by
  constructor
  · intro h
    by_contra k
    exact absurd h (not_le.mpr (Real.strictAntiOn_arccos ⟨by linarith, h1⟩ (abs_mem hx hy) (not_le.mp k)))
  · exact fun h => Real.arccos_le_arccos h

theorem angle_eq_iff {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {x y : E4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : angle x y = Real.arccos c ↔ |⟪x, y⟫| = c :=
  ⟨fun h => Real.arccos_injOn (abs_mem hx hy) ⟨by linarith, h1⟩ h, fun h => by unfold angle; rw [h]⟩

/-- The least angle is at least `arccos c` if and only if `|⟪Y i, Y j⟫| ≤ c` for all `i ≠ j`. -/
theorem le_least_iff {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {Y : Fin n → E4} (hY : AreLines Y) {a b : Fin n} (hab : a ≠ b) :
    Real.arccos c ≤ least Y ↔ CoherenceLE Y c := by
  constructor
  · exact fun h i j k => (le_angle_iff h0 h1 (hY i) (hY j)).mp (h.trans (least_le Y k))
  · intro h
    obtain ⟨i, j, k, e⟩ := least_attained Y hab
    rw [e]
    exact (le_angle_iff h0 h1 (hY i) (hY j)).mpr (h i j k)

/-- If `|⟪X i, X j⟫| ≤ c` for all `i ≠ j`, with equality for some pair, the least angle is `arccos c`. -/
theorem least_eq {c : ℝ} {k : ℕ} {X : Fin n → E4} (hX : IsPacking X c k) : 0 ≤ c ∧ c ≤ 1 ∧ least X = Real.arccos c := by
  obtain ⟨a, b, hab, e⟩ := hX.coherenceGE
  have e : |⟪X a, X b⟫| = c := le_antisymm (hX.2.1 a b hab) e
  have h0 : 0 ≤ c := e ▸ abs_nonneg _
  have h1 : c ≤ 1 := e ▸ (abs_mem (hX.1 a) (hX.1 b)).2
  refine ⟨h0, h1, le_antisymm ?_ ((le_least_iff h0 h1 hX.1 hab).mpr hX.2.1)⟩
  have := least_le X hab
  rwa [(angle_eq_iff h0 h1 (hX.1 a) (hX.1 b)).mpr e] at this

/-- Congruent families of lines have the same least angle. -/
theorem least_congruent {X Y : Fin n → E4} (h : Congruent X Y) : least Y = least X := by
  obtain ⟨U, σ, ε, u, h⟩ := h
  have one : ∀ i, |ε i| = 1 := fun i => by rcases u i with q | q <;> simp [q]
  have key : ∀ i j, angle (Y i) (Y j) = angle (X (σ i)) (X (σ j)) := fun i j => by
    unfold angle
    rw [h, h, real_inner_smul_left, real_inner_smul_right, U.inner_map_map, abs_mul, abs_mul, one, one, one_mul, one_mul]
  unfold least
  congr 1
  ext d
  constructor
  · rintro ⟨i, j, k, rfl⟩
    exact ⟨σ i, σ j, σ.injective.ne k, key i j⟩
  · rintro ⟨i, j, k, rfl⟩
    exact ⟨σ.symm i, σ.symm j, σ.symm.injective.ne k, by rw [key, σ.apply_symm_apply, σ.apply_symm_apply]⟩

/-- vectors that are congruent to unit vectors are unit vectors -/
theorem areLines_congruent {X Y : Fin n → E4} (h : Congruent X Y) (hX : AreLines X) : AreLines Y := by
  obtain ⟨U, σ, ε, u, h⟩ := h
  intro i
  rw [h, norm_smul, U.norm_map, hX, mul_one]
  rcases u i with q | q <;> simp [q]

/-- **The greatest least angle.** Suppose that `X` has the least angle `arccos c`, and that `|⟪Y i, Y j⟫| ≤ c` for all `i ≠ j` holds for the lines `Y` in the class `Good`
and for no others. Suppose that the least angle of all lines of this class is `arccos c`. Then no `n` lines have a greater least angle than `X`, and `Good` is the class of the
lines with the same least angle. -/
theorem greatest {c : ℝ} {k : ℕ} {X : Fin n → E4} (hX : IsPacking X c k) {Good : (Fin n → E4) → Prop} (good : ∀ Y, AreLines Y → (CoherenceLE Y c ↔ Good Y))
    (same : ∀ Y, Good Y → least Y = Real.arccos c) {Y : Fin n → E4} (hY : AreLines Y) : least Y ≤ least X ∧ (least Y = least X ↔ Good Y) := by
  obtain ⟨h0, h1, e⟩ := least_eq hX
  obtain ⟨a, b, hab, -⟩ := hX.coherenceGE
  have key : least X ≤ least Y → Good Y := fun h => (good Y hY).1 ((le_least_iff h0 h1 hY hab).mp (e ▸ h))
  refine ⟨?_, fun h => key h.ge, fun h => (same Y h).trans e.symm⟩
  by_contra k
  exact k ((same Y (key (not_le.mp k).le)).trans e.symm).le

/-- **The pairs of lines at the least angle** are the pairs with a sign `±1` in the table `S` of the contacts. -/
theorem abs_inner_iff {X : Fin n → E4} {S P Q : Fin n → Fin n → ℤ} {c : ℝ} (h : gramE X = refG P Q c) (t : TabOk S P Q) (h1 : 1 / 3 < c) (h2 : c < 1 / 2)
    {i j : Fin n} (hij : i ≠ j) : |⟪X i, X j⟫| = c ↔ S i j ≠ 0 := (abs_inner_table h t h1 h2 hij).2

end LinesR4.LeastAngle
end
