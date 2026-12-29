import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Decimals of an angle in degrees

`degrees_between` derives decimals of the angle `arccos c` in degrees from decimals of `c`. It compares `c` with the first terms of the cosine series at two
rational numbers slightly below and above the angle in radians, and uses the bounds of Mathlib for `π`.
-/

noncomputable section
namespace LinesR4

/-- the first eleven terms of the cosine series -/
def cosSum (x : ℝ) : ℝ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 +
  x ^ 16 / 20922789888000 - x ^ 18 / 6402373705728000 + x ^ 20 / 2432902008176640000

theorem cos_near {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 5 / 4) : |Real.cos x - cosSum x| ≤ 1 / 10 ^ 17 := by
  have n : ‖(x * Complex.I : ℂ)‖ ≤ 5 / 4 := by simp [abs_of_nonneg h0, h1]
  have b := Complex.exp_bound' (x := (x * Complex.I : ℂ)) (n := 22) (by rw [div_le_iff₀ (by positivity)]; refine n.trans ?_; norm_num)
  have s : (∑ m ∈ Finset.range 22, (x * Complex.I : ℂ) ^ m / m.factorial).re = cosSum x := by
    have p : ∀ k : ℕ, ((x * Complex.I : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) * Complex.I ^ (k % 4) := fun k => by
      rw [mul_pow, Complex.ofReal_pow, ← Complex.I_pow_eq_pow_mod]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p, Complex.add_re, zero_add]
    norm_num [Nat.factorial, pow_succ, Complex.div_re, Complex.normSq]
    unfold cosSum
    ring
  have r : |Real.cos x - cosSum x| ≤ ‖Complex.exp (x * Complex.I) - ∑ m ∈ Finset.range 22, (x * Complex.I : ℂ) ^ m / m.factorial‖ := by
    refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, s, Complex.exp_ofReal_mul_I_re]
  refine (r.trans b).trans ?_
  have q := pow_le_pow_left₀ (norm_nonneg _) n 22
  calc _ ≤ (5 / 4 : ℝ) ^ 22 / Nat.factorial 22 * 2 := by gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

/-- **Decimals of the angle in degrees.** `d₁ < arccos c < d₂` in degrees, if `d₁` and `d₂` are at most as large and as small as the angles `r₁`, `r₂` (in radians),
and the first terms of the cosine series separate `cos r₁`, `c` and `cos r₂`. -/
theorem degrees_between {c a b d₁ d₂ r₁ r₂ : ℝ} (ha : a ≤ c) (hb : c ≤ b) (hd : 0 ≤ d₁) (h0 : 0 ≤ r₁) (h1 : r₁ ≤ 5 / 4) (h0' : 0 ≤ r₂) (h1' : r₂ ≤ 5 / 4)
    (e₁ : d₁ * 3.14159265358979323847 / 180 ≤ r₁) (e₂ : r₂ ≤ d₂ * 3.14159265358979323846 / 180)
    (c₁ : b + 1 / 10 ^ 17 < cosSum r₁) (c₂ : cosSum r₂ + 1 / 10 ^ 17 < a) :
    d₁ < Real.arccos c * 180 / Real.pi ∧ Real.arccos c * 180 / Real.pi < d₂ := by
  have p1 := Real.pi_gt_d20; have p2 := Real.pi_lt_d20
  have pp : 0 < Real.pi := Real.pi_pos
  have x := (abs_le.mp (cos_near h0 h1)).1; have y := (abs_le.mp (cos_near h0' h1')).2
  have u : r₁ < Real.arccos c := by
    rw [← Real.arccos_cos h0 (by linarith)]
    exact Real.arccos_lt_arccos (by have := Real.neg_one_le_cos r₂; linarith) (by linarith) (Real.cos_le_one _)
  have v : Real.arccos c < r₂ := by
    rw [← Real.arccos_cos h0' (by linarith)]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) (by linarith) (by have := Real.cos_le_one r₁; linarith)
  have hd' : 0 ≤ d₂ := by
    by_contra k
    have : d₂ * 3.14159265358979323846 / 180 < 0 := by have := not_le.mp k; linarith
    linarith
  constructor
  · rw [lt_div_iff₀ pp]
    have : d₁ * Real.pi ≤ d₁ * 3.14159265358979323847 := mul_le_mul_of_nonneg_left p2.le hd
    linarith
  · rw [div_lt_iff₀ pp]
    have : d₂ * 3.14159265358979323846 ≤ d₂ * Real.pi := mul_le_mul_of_nonneg_left p1.le hd'
    linarith

end LinesR4
end
