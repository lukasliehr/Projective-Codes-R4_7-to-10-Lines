import LinesR4.Definitions
import LinesR4.Table
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# From Gram matrices to vectors

Two families of vectors in `ℝ⁴` with the same Gram matrix differ by an orthogonal transformation (`exists_isometry`), so that congruent families of lines are those whose Gram matrices are
the same up to numbering and signs (`congruent_iff`). The inner products and the contacts of a configuration are read from its integer tables (`isPacking_of_table`), and its optimality
follows from the uniqueness of its Gram matrix (`optimal_of_unique`).
-/

namespace LinesR4
open Finset
open scoped RealInnerProductSpace

variable {N : ℕ}

/-- the Gram matrix -/
noncomputable def gramE (X : Fin N → E4) : Fin N → Fin N → ℝ := fun i j => ⟪X i, X j⟫

theorem inner_sum4 (x y : E4) : ⟪x, y⟫ = ∑ k, x k * y k := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun k _ => by simp [mul_comm]

/-- **Two lists of vectors with the same Gram matrix differ by an orthogonal transformation.** -/
theorem exists_isometry {X Y : Fin N → E4} (h : ∀ i j, ⟪X i, X j⟫ = ⟪Y i, Y j⟫) : ∃ R : E4 ≃ₗᵢ[ℝ] E4, ∀ i, Y i = R (X i) := by
  let f : (Fin N → ℝ) →ₗ[ℝ] E4 := Fintype.linearCombination ℝ X
  let g : (Fin N → ℝ) →ₗ[ℝ] E4 := Fintype.linearCombination ℝ Y
  have fa : ∀ a, f a = ∑ i, a i • X i := fun a => Fintype.linearCombination_apply ℝ X a
  have ga : ∀ a, g a = ∑ i, a i • Y i := fun a => Fintype.linearCombination_apply ℝ Y a
  have nm : ∀ a, ‖f a‖ = ‖g a‖ := fun a => by
    have : ⟪f a, f a⟫ = ⟪g a, g a⟫ := by
      rw [fa, ga, sum_inner, sum_inner]
      refine sum_congr rfl fun i _ => ?_
      rw [inner_sum, inner_sum]
      exact sum_congr rfl fun j _ => by simp only [real_inner_smul_left, real_inner_smul_right, h]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have kr : LinearMap.ker f ≤ LinearMap.ker g := fun a ha => by
    rw [LinearMap.mem_ker] at ha ⊢
    rw [← norm_eq_zero, ← nm, ha, norm_zero]
  let e := f.quotKerEquivRange
  let L : LinearMap.range f →ₗ[ℝ] E4 := (Submodule.liftQ _ g kr).comp e.symm.toLinearMap
  have La : ∀ a, L ⟨f a, LinearMap.mem_range_self f a⟩ = g a := fun a => by
    have : e.symm ⟨f a, LinearMap.mem_range_self f a⟩ = Submodule.Quotient.mk a := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    show Submodule.liftQ _ g kr (e.symm _) = _
    rw [this]; exact Submodule.liftQ_apply _ _ _
  let I : LinearMap.range f →ₗᵢ[ℝ] E4 := ⟨L, by
    rintro ⟨_, a, rfl⟩
    rw [La, ← nm]; rfl⟩
  let J := I.extend
  refine ⟨LinearIsometryEquiv.ofSurjective J (LinearMap.injective_iff_surjective.1 J.injective), fun i => ?_⟩
  have fi : f (Pi.single i 1) = X i := by rw [fa]; simp [Pi.single_apply]
  have gi : g (Pi.single i 1) = Y i := by rw [ga]; simp [Pi.single_apply]
  have := I.extend_apply ⟨f (Pi.single i 1), LinearMap.mem_range_self f _⟩
  simp only [fi] at this
  rw [LinearIsometryEquiv.coe_ofSurjective, this, ← gi, ← La]
  simp only [fi]; rfl

theorem congruent_iff {X Y : Fin N → E4} : Congruent X Y ↔ Same (gramE X) (gramE Y) := by
  constructor
  · rintro ⟨R, σ, ε, hε, h⟩
    refine ⟨σ, ε, hε, ?_⟩
    funext i j
    simp only [gramE, act, h, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map]; ring
  · rintro ⟨σ, ε, hε, h⟩
    obtain ⟨R, hR⟩ := exists_isometry (X := fun i => ε i • X (σ i)) (Y := Y) fun i j => by
      have := congrFun (congrFun h i) j
      simp only [gramE, act] at this
      rw [this]; simp only [real_inner_smul_left, real_inner_smul_right]; ring
    exact ⟨R, σ, ε, hε, fun i => by rw [hR, map_smul]⟩

theorem Congruent.symm {X Y : Fin N → E4} (h : Congruent X Y) : Congruent Y X := congruent_iff.2 (congruent_iff.1 h).symm

theorem Congruent.trans {X Y Z : Fin N → E4} (h : Congruent X Y) (h' : Congruent Y Z) : Congruent X Z :=
  congruent_iff.2 ((congruent_iff.1 h).trans (congruent_iff.1 h'))

theorem code_of {Y : Fin N → E4} {c : ℝ} (h : AreLines Y) (h' : CoherenceLE Y c) : Code N c (gramE Y) where
  rank4 := ⟨fun i k => Y i k, fun i j => inner_sum4 _ _⟩
  diag i := by rw [gramE, real_inner_self_eq_norm_sq, h i, one_pow]
  coh := h'

theorem Congruent.coherenceLE {X Y : Fin N → E4} {c : ℝ} (h : Congruent X Y) (hX : CoherenceLE X c) : CoherenceLE Y c := by
  obtain ⟨σ, ε, hε, h⟩ := congruent_iff.1 h
  intro i j hij
  have : ⟪Y i, Y j⟫ = ε i * ε j * ⟪X (σ i), X (σ j)⟫ := congrFun (congrFun h i) j
  rw [this, abs_mul, abs_mul, hε.abs, hε.abs, one_mul, one_mul]
  exact hX _ _ fun e => hij (σ.injective e)

/-- a contact of `X` is a contact of a congruent `Y` -/
theorem Congruent.coherenceGE {X Y : Fin N → E4} {c : ℝ} (h : Congruent X Y) (hX : CoherenceGE X c) : CoherenceGE Y c := by
  obtain ⟨σ, ε, hε, h⟩ := congruent_iff.1 h
  obtain ⟨i, j, hij, hc⟩ := hX
  refine ⟨σ.symm i, σ.symm j, fun e => hij (σ.symm.injective e), ?_⟩
  have : ⟪Y (σ.symm i), Y (σ.symm j)⟫ = ε (σ.symm i) * ε (σ.symm j) * ⟪X i, X j⟫ := by
    have := congrFun (congrFun h (σ.symm i)) (σ.symm j)
    simpa only [gramE, act, Equiv.apply_symm_apply] using this
  rwa [this, abs_mul, abs_mul, hε.abs, hε.abs, one_mul, one_mul]

/-- the inner products of two different lines are at most `c` in absolute value, and equal to `c` exactly at the contacts -/
theorem abs_inner_table {X : Fin N → E4} {S P Q : Fin N → Fin N → ℤ} {c : ℝ} (h : gramE X = refG P Q c) (t : TabOk S P Q) (h1 : 1 / 3 < c) (h2 : c < 1 / 2)
    {i j : Fin N} (hij : i ≠ j) : |⟪X i, X j⟫| ≤ c ∧ (|⟪X i, X j⟫| = c ↔ S i j ≠ 0) := by
  have g : ∀ i j, ⟪X i, X j⟫ = P i j / 3 + Q i j * c := fun i j => congrFun (congrFun h i) j
  have := t i j
  rw [if_neg hij] at this
  rw [g]
  have c0 : |c| = c := abs_of_pos (by linarith)
  rcases this with ⟨p, q, s⟩ | ⟨s, o⟩
  · have : |(P i j : ℝ) / 3 + Q i j * c| = c := by rw [p, q]; rcases s with s | s <;> rw [s] <;> simp [c0]
    exact ⟨this.le, fun _ => by rcases s with s | s <;> rw [s] <;> decide, fun _ => this⟩
  · have : |(P i j : ℝ) / 3 + Q i j * c| < c := by
      rcases o with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q, abs_lt] <;> push_cast <;> constructor <;> linarith
    exact ⟨this.le, fun e => absurd e this.ne, fun e => absurd s e⟩

/-- `IsPacking` from the tables -/
theorem isPacking_of_table {X : Fin N → E4} {S P Q : Fin N → Fin N → ℤ} {c : ℝ} {k : ℕ} (h : gramE X = refG P Q c) (t : TabOk S P Q)
    (h1 : 1 / 3 < c) (h2 : c < 1 / 2) (hk : (univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ S p.1 p.2 ≠ 0).card = k) (k1 : 1 ≤ k) : IsPacking X c k := by
  have g : ∀ i j, ⟪X i, X j⟫ = P i j / 3 + Q i j * c := fun i j => congrFun (congrFun h i) j
  have key : ∀ i j, i ≠ j → |⟪X i, X j⟫| ≤ c ∧ (|⟪X i, X j⟫| = c ↔ S i j ≠ 0) := fun _ _ hij => abs_inner_table h t h1 h2 hij
  refine ⟨fun i => ?_, fun i j hij => (key i j hij).1, ?_, k1⟩
  · have := t i i
    rw [if_pos rfl] at this
    have e : ‖X i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, g, this.1, this.2.1]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [e, one_pow])
  · have : contacts X c = ↑(univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ S p.1 p.2 ≠ 0) := by
      ext p
      simp only [contacts, Set.mem_ofPred_eq, coe_filter, mem_univ, true_and]
      exact and_congr_right fun hp => (key _ _ hp.ne).2
    rw [this, Set.ncard_coe_finset, hk]

theorem IsPacking.coherenceGE {X : Fin N → E4} {c : ℝ} {k : ℕ} (h : IsPacking X c k) : CoherenceGE X c := by
  have : (contacts X c).ncard ≠ 0 := by rw [h.2.2.1]; exact (Nat.lt_of_lt_of_le Nat.zero_lt_one h.2.2.2).ne'
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero this
  exact ⟨p.1, p.2, hp.1.ne, hp.2.ge⟩

/-- Optimality and uniqueness from the statement about Gram matrices -/
theorem optimal_of_unique {ι : Type} {X : ι → Fin N → E4} {G : ι → Fin N → Fin N → ℝ} {c : ℝ} {k : ι → ℕ} (hG : ∀ r, gramE (X r) = G r)
    (hp : ∀ r, IsPacking (X r) c (k r)) (u : Unique c G) (Y : Fin N → E4) (hY : AreLines Y) :
    CoherenceGE Y c ∧ (CoherenceLE Y c ↔ ∃ r, Congruent (X r) Y) := by
  have m : CoherenceLE Y c → ∃ r, Congruent (X r) Y := fun h => by
    obtain ⟨r, hr⟩ := u _ (code_of hY h)
    exact ⟨r, (congruent_iff.2 (by rw [hG]; exact hr)).symm⟩
  refine ⟨?_, m, fun ⟨r, h⟩ => h.coherenceLE (hp r).2.1⟩
  by_contra no
  simp only [CoherenceGE, not_exists, not_and, not_le] at no
  obtain ⟨r, h⟩ := m fun i j hij => (no i j hij).le
  obtain ⟨i, j, hij, h'⟩ := h.coherenceGE (hp r).coherenceGE
  exact absurd h' (not_le.2 (no i j hij))

end LinesR4
