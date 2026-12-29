import LinesR4.ContactRank
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The quadratic form of the contact test

Let `Δ = y yᵀ - x xᵀ` be the difference of the Gram matrix of any lines and of the one of the best configuration. If the deficits `t p q * Δ p q` at the contacts are nonnegative and have a sum of at most `2 τ`,
then the quadratic form `∑ κ p q r s * Δ p q * Δ r s` is not positive (`form_nonpos`). If the form is positive definite, then `Δ = 0`.
-/

namespace LinesR4
open Matrix Finset

variable {n k m : ℕ}

theorem sum4_split (f g : Fin n → Fin n → ℝ) : ∑ p, ∑ q, ∑ r, ∑ s, f p q * g r s = (∑ p, ∑ q, f p q) * ∑ r, ∑ s, g r s := by
  simp only [← mul_sum, ← sum_mul]

/-- `λ(p, r)` for the two rows `p`, `r` and the two columns `a.1`, `a.2` of `B`: a minor of `B` -/
def minor2 (B : Matrix (Fin n) (Fin k) ℝ) (a : Fin k × Fin k) (p r : Fin n) : ℝ := B p a.1 * B r a.2 - B p a.2 * B r a.1

/-- The coefficient of `Δ p q * Δ r s` -/
def kappa (τ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) (H : Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ) (t : Fin n → Fin n → ℝ)
    (C : Fin n → Fin n → Fin n → Fin n → ℝ) (D : Matrix (Fin m) (Fin m) ℝ) (a : Fin m → Fin k × Fin k) (p q r s : Fin n) : ℝ :=
  t p q * (B * H p q * Bᵀ) r s - τ * (M p r * M q s) - t p q * t r s * C p q r s - ∑ i, ∑ j, D i j * (minor2 B (a i) p r * minor2 B (a j) q s)

/-- the compression of `Δ` to the columns of `B` is the Gram matrix of the rows of `yᵀ B` -/
theorem compress {x y : Matrix (Fin n) (Fin 4) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hB : xᵀ * B = 0) (i j : Fin k) :
    ∑ p, ∑ q, B p i * (y * yᵀ - x * xᵀ) p q * B q j = ∑ l, (yᵀ * B) l i * (yᵀ * B) l j := by
  have h : Bᵀ * (y * yᵀ - x * xᵀ) * B = (yᵀ * B)ᵀ * (yᵀ * B) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, show Bᵀ * (x * xᵀ) * B = Bᵀ * x * (xᵀ * B) by simp only [Matrix.mul_assoc], hB, Matrix.mul_zero, sub_zero, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
  have h' := congrFun (congrFun h i) j
  rw [mul_apply, mul_apply] at h'
  simp only [mul_apply (M := Bᵀ), transpose_apply, sum_mul] at h'
  rw [sum_comm]; exact h'

/-- `⟨A, Bᵀ Δ B⟩ ≥ 0` for `A ≥ 0` -/
theorem inner_psd_nonneg {x y : Matrix (Fin n) (Fin 4) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hB : xᵀ * B = 0) {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) :
    0 ≤ ∑ r, ∑ s, (B * A * Bᵀ) r s * (y * yᵀ - x * xᵀ) r s := by
  set w := yᵀ * B with hw
  set Δ := y * yᵀ - x * xᵀ with hΔ
  have hY : ∀ i j, ∑ p, ∑ q, B p i * Δ p q * B q j = ∑ l, w l i * w l j := compress hB
  have h1 : ∑ r, ∑ s, (B * A * Bᵀ) r s * Δ r s = ∑ i, ∑ j, A i j * ∑ p, ∑ q, B p i * Δ p q * B q j := by
    simp only [mul_apply, transpose_apply, sum_mul, mul_sum]
    calc _ = ∑ r, ∑ s, ∑ i, ∑ j, B r i * A i j * B s j * Δ r s := sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_comm
      _ = ∑ r, ∑ i, ∑ s, ∑ j, B r i * A i j * B s j * Δ r s := sum_congr rfl fun r _ => sum_comm
      _ = ∑ i, ∑ r, ∑ s, ∑ j, B r i * A i j * B s j * Δ r s := sum_comm
      _ = ∑ i, ∑ r, ∑ j, ∑ s, B r i * A i j * B s j * Δ r s := sum_congr rfl fun i _ => sum_congr rfl fun r _ => sum_comm
      _ = ∑ i, ∑ j, ∑ r, ∑ s, B r i * A i j * B s j * Δ r s := sum_congr rfl fun i _ => sum_comm
      _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
  have h2 : ∑ i, ∑ j, A i j * ∑ l, w l i * w l j = ∑ l, star (w l) ⬝ᵥ (A *ᵥ w l) := by
    simp only [dotProduct, mulVec, mul_sum, star_trivial, Pi.star_apply]
    rw [sum_comm' (s := univ) (t := fun _ => univ) (t' := univ) (s' := fun _ => univ) (by simp)]
    calc _ = ∑ j, ∑ l, ∑ i, A i j * (w l i * w l j) := sum_congr rfl fun j _ => sum_comm
      _ = ∑ l, ∑ j, ∑ i, A i j * (w l i * w l j) := sum_comm
      _ = ∑ l, ∑ i, ∑ j, A i j * (w l i * w l j) := sum_congr rfl fun l _ => sum_comm
      _ = _ := sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h1]; simp only [hY]; rw [h2]
  exact sum_nonneg fun l _ => hA.dotProduct_mulVec_nonneg (w l)

/-- the term with the second compound -/
theorem compound_nonneg {x y : Matrix (Fin n) (Fin 4) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hB : xᵀ * B = 0) {D : Matrix (Fin m) (Fin m) ℝ} (hD : D.PosSemidef) (a : Fin m → Fin k × Fin k) :
    0 ≤ ∑ p, ∑ q, ∑ r, ∑ s, (∑ i, ∑ j, D i j * (minor2 B (a i) p r * minor2 B (a j) q s)) * ((y * yᵀ - x * xᵀ) p q * (y * yᵀ - x * xᵀ) r s) := by
  set w := yᵀ * B with hw
  set Δ := y * yᵀ - x * xᵀ with hΔ
  have hY : ∀ i j, ∑ p, ∑ q, B p i * Δ p q * B q j = ∑ l, w l i * w l j := compress hB
  have h1 : ∀ i j, ∑ p, ∑ q, ∑ r, ∑ s, (minor2 B (a i) p r * minor2 B (a j) q s) * (Δ p q * Δ r s)
      = ∑ e, ∑ f, (w e (a i).1 * w f (a i).2 - w e (a i).2 * w f (a i).1) * (w e (a j).1 * w f (a j).2 - w e (a j).2 * w f (a j).1) := by
    intro i j
    obtain ⟨i1, i2⟩ := a i; obtain ⟨j1, j2⟩ := a j
    have e1 : ∀ p q r s, (minor2 B (i1, i2) p r * minor2 B (j1, j2) q s) * (Δ p q * Δ r s)
        = (B p i1 * Δ p q * B q j1) * (B r i2 * Δ r s * B s j2) - (B p i1 * Δ p q * B q j2) * (B r i2 * Δ r s * B s j1)
          - (B p i2 * Δ p q * B q j1) * (B r i1 * Δ r s * B s j2) + (B p i2 * Δ p q * B q j2) * (B r i1 * Δ r s * B s j1) := by
      intro p q r s; simp only [minor2]; ring
    simp only [e1, sum_add_distrib, sum_sub_distrib, sum4_split, hY]
    simp only [sum_mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring
  have h2 : ∑ p, ∑ q, ∑ r, ∑ s, (∑ i, ∑ j, D i j * (minor2 B (a i) p r * minor2 B (a j) q s)) * (Δ p q * Δ r s)
      = ∑ i, ∑ j, D i j * ∑ p, ∑ q, ∑ r, ∑ s, (minor2 B (a i) p r * minor2 B (a j) q s) * (Δ p q * Δ r s) := by
    have e : ∀ F : Fin m → Fin n → Fin n → Fin n → Fin n → ℝ, ∑ p, ∑ q, ∑ r, ∑ s, ∑ i, F i p q r s = ∑ i, ∑ p, ∑ q, ∑ r, ∑ s, F i p q r s := fun F => by
      calc _ = ∑ p, ∑ q, ∑ r, ∑ i, ∑ s, F i p q r s := sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_comm
        _ = ∑ p, ∑ q, ∑ i, ∑ r, ∑ s, F i p q r s := sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_comm
        _ = ∑ p, ∑ i, ∑ q, ∑ r, ∑ s, F i p q r s := sum_congr rfl fun p _ => sum_comm
        _ = _ := sum_comm
    simp only [sum_mul, mul_sum]
    rw [e]
    refine sum_congr rfl fun i _ => ?_
    rw [e]
    exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
  rw [h2]; simp only [h1]
  set μ : Fin 4 → Fin 4 → Fin m → ℝ := fun e f i => w e (a i).1 * w f (a i).2 - w e (a i).2 * w f (a i).1 with hμ
  have h3 : ∑ i, ∑ j, D i j * ∑ e, ∑ f, μ e f i * μ e f j = ∑ e, ∑ f, star (μ e f) ⬝ᵥ (D *ᵥ μ e f) := by
    simp only [dotProduct, mulVec, mul_sum, star_trivial, Pi.star_apply]
    calc _ = ∑ i, ∑ e, ∑ j, ∑ f, D i j * (μ e f i * μ e f j) := sum_congr rfl fun i _ => sum_comm
      _ = ∑ e, ∑ i, ∑ j, ∑ f, D i j * (μ e f i * μ e f j) := sum_comm
      _ = ∑ e, ∑ i, ∑ f, ∑ j, D i j * (μ e f i * μ e f j) := sum_congr rfl fun e _ => sum_congr rfl fun i _ => sum_comm
      _ = ∑ e, ∑ f, ∑ i, ∑ j, D i j * (μ e f i * μ e f j) := sum_congr rfl fun e _ => sum_comm
      _ = _ := sum_congr rfl fun e _ => sum_congr rfl fun f _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h3]
  exact sum_nonneg fun e _ => sum_nonneg fun f _ => hD.dotProduct_mulVec_nonneg (μ e f)

/-- **The form of the contact test is not positive at a competitor.** -/
theorem form_nonpos {x y : Matrix (Fin n) (Fin 4) ℝ} {τ : ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} {L : Matrix (Fin k) (Fin k) ℝ}
    {H : Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ} {t : Fin n → Fin n → ℝ} {C : Fin n → Fin n → Fin n → Fin n → ℝ} {D : Matrix (Fin m) (Fin m) ℝ} (a : Fin m → Fin k × Fin k)
    (hB : xᵀ * B = 0) (hL : Lᵀ = L) (hM : M.PosDef) (h1 : (M - B * L * Bᵀ).PosSemidef) (h2 : (M + B * L * Bᵀ).PosSemidef) (hx : (xᵀ * M * x - 1).PosSemidef)
    (hH : ∀ p q, (L - H p q).PosSemidef) (hC : ∀ p q r s, 0 ≤ C p q r s) (hD : D.PosSemidef)
    (ht : ∀ p q, 0 ≤ t p q * (y * yᵀ - x * xᵀ) p q) (hτ : ∑ p, ∑ q, t p q * (y * yᵀ - x * xᵀ) p q ≤ 2 * τ) :
    ∑ p, ∑ q, ∑ r, ∑ s, kappa τ M B H t C D a p q r s * ((y * yᵀ - x * xᵀ) p q * (y * yᵀ - x * xᵀ) r s) ≤ 0 := by
  have hBx : Bᵀ * x = 0 := by rw [← transpose_transpose (Bᵀ * x), transpose_mul, transpose_transpose, hB, transpose_zero]
  have hZs : (B * L * Bᵀ)ᵀ = B * L * Bᵀ := by rw [transpose_mul, transpose_mul, transpose_transpose, hL, Matrix.mul_assoc]
  have hZx : B * L * Bᵀ * x = 0 := by rw [Matrix.mul_assoc, hBx, Matrix.mul_zero]
  have w1 := weighted_rank x y M _ hZs hM h1 h2 hx hZx
  have w1' := weighted_rank x y M (-(B * L * Bᵀ)) (by rw [transpose_neg, hZs]) hM (by rwa [sub_neg_eq_add]) (by rwa [← sub_eq_add_neg]) hx (by rw [Matrix.neg_mul, hZx, neg_zero])
  rw [Matrix.neg_mul, trace_neg] at w1'
  have w2 := compound_nonneg (y := y) hB hD a
  have w3 : ∀ p q, 0 ≤ ∑ r, ∑ s, (B * (L - H p q) * Bᵀ) r s * (y * yᵀ - x * xᵀ) r s := fun p q => inner_psd_nonneg hB (hH p q)
  have hΔs : ∀ p q, (y * yᵀ - x * xᵀ) p q = (y * yᵀ - x * xᵀ) q p := fun p q => by
    simp only [Matrix.sub_apply, mul_apply, transpose_apply, mul_comm (y q _), mul_comm (x q _)]
  have hMs : ∀ i j, M i j = M j i := fun i j => by simpa using (hM.isHermitian.apply i j).symm
  generalize y * yᵀ - x * xᵀ = Δ at *
  have e1 : (B * L * Bᵀ * Δ).trace = ∑ r, ∑ s, (B * L * Bᵀ) r s * Δ r s := by
    simp only [trace, diag_apply, mul_apply (N := Δ)]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [hΔs s r]
  have e2 : (M * Δ * M * Δ).trace = ∑ p, ∑ q, ∑ r, ∑ s, M p r * M q s * (Δ p q * Δ r s) := by
    simp only [trace, diag_apply, mul_apply, sum_mul]
    calc _ = ∑ r, ∑ s, ∑ q, ∑ p, M r p * Δ p q * M q s * Δ s r := rfl
      _ = ∑ r, ∑ s, ∑ p, ∑ q, M r p * Δ p q * M q s * Δ s r := sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_comm
      _ = ∑ r, ∑ p, ∑ s, ∑ q, M r p * Δ p q * M q s * Δ s r := sum_congr rfl fun r _ => sum_comm
      _ = ∑ p, ∑ r, ∑ s, ∑ q, M r p * Δ p q * M q s * Δ s r := sum_comm
      _ = ∑ p, ∑ r, ∑ q, ∑ s, M r p * Δ p q * M q s * Δ s r := sum_congr rfl fun p _ => sum_congr rfl fun r _ => sum_comm
      _ = ∑ p, ∑ q, ∑ r, ∑ s, M r p * Δ p q * M q s * Δ s r := sum_congr rfl fun p _ => sum_comm
      _ = _ := sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [hMs r p, hΔs s r]; ring
  have e3 : 0 ≤ ∑ p, ∑ q, t p q * Δ p q * (∑ r, ∑ s, (B * (L - H p q) * Bᵀ) r s * Δ r s) :=
    sum_nonneg fun p _ => sum_nonneg fun q _ => mul_nonneg (ht p q) (w3 p q)
  have e4 : 0 ≤ ∑ p, ∑ q, ∑ r, ∑ s, t p q * t r s * C p q r s * (Δ p q * Δ r s) :=
    sum_nonneg fun p _ => sum_nonneg fun q _ => sum_nonneg fun r _ => sum_nonneg fun s _ => by
      have := mul_nonneg (mul_nonneg (ht p q) (ht r s)) (hC p q r s); linarith
  have e5 : ∑ p, ∑ q, t p q * Δ p q * (∑ r, ∑ s, (B * (L - H p q) * Bᵀ) r s * Δ r s)
      = (∑ p, ∑ q, t p q * Δ p q) * (∑ r, ∑ s, (B * L * Bᵀ) r s * Δ r s) - ∑ p, ∑ q, ∑ r, ∑ s, t p q * (B * H p q * Bᵀ) r s * (Δ p q * Δ r s) := by
    rw [← sum4_split (fun p q => t p q * Δ p q) fun r s => (B * L * Bᵀ) r s * Δ r s]
    simp only [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]; ring
  have e6 : ∑ p, ∑ q, ∑ r, ∑ s, kappa τ M B H t C D a p q r s * (Δ p q * Δ r s)
      = ∑ p, ∑ q, ∑ r, ∑ s, t p q * (B * H p q * Bᵀ) r s * (Δ p q * Δ r s) - τ * ∑ p, ∑ q, ∑ r, ∑ s, M p r * M q s * (Δ p q * Δ r s)
        - ∑ p, ∑ q, ∑ r, ∑ s, t p q * t r s * C p q r s * (Δ p q * Δ r s)
        - ∑ p, ∑ q, ∑ r, ∑ s, (∑ i, ∑ j, D i j * (minor2 B (a i) p r * minor2 B (a j) q s)) * (Δ p q * Δ r s) := by
    simp only [mul_sum (a := τ), ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [kappa]; ring
  rw [e1, e2] at w1 w1'
  rw [e6]
  set Q := ∑ p, ∑ q, ∑ r, ∑ s, M p r * M q s * (Δ p q * Δ r s)
  have hT : 0 ≤ ∑ p, ∑ q, t p q * Δ p q := sum_nonneg fun p _ => sum_nonneg fun q _ => ht p q
  have hQ : 0 ≤ Q := by linarith
  have e7 := mul_le_mul_of_nonneg_left w1 hT
  have e8 := mul_le_mul_of_nonneg_right hτ hQ
  linarith

end LinesR4
