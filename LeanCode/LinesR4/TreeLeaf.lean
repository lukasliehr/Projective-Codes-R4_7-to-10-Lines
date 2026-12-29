import LinesR4.Gram
import LinesR4.RankTest

/-!
# A leaf of a box tree over the real numbers

The numbers `x i j = A |G i j|` lie in the box `[lo, hi]`. The rank test, the trace test and the additional rows add up to a sum of terms `C² + x (x - d)`, one for each pair `i < j`, and on the box
`x (x - d) ≤ g⁺ hi - g⁻ lo - lo hi` with `g = lo + hi - d`. If the total is negative, the box is excluded. All quantities are scaled by the same factor `M`.
-/

namespace LinesR4
open Finset

variable {N : ℕ} {c : ℝ}

/-- the largest value of `C² + x (x - d)`, `d = 2 s (C - D) + L`, for `x` between `lo` and `hi` -/
noncomputable def edgeR (s C D L lo hi : ℝ) : ℝ := let g := lo + hi + 2 * s * (D - C) - L; C ^ 2 + max g 0 * hi - max (-g) 0 * lo - lo * hi

theorem edgeR_ge {s C D L lo hi x G : ℝ} (hs : s = 1 ∨ s = -1) (hx : G = s * x) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    (G - C) ^ 2 + 2 * (D * G) - L * x ≤ edgeR s C D L lo hi := by
  have k := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  have q : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have e : (G - C) ^ 2 + 2 * (D * G) - L * x = C ^ 2 + x * x + (2 * s * (D - C) - L) * x := by rw [hx]; linear_combination x ^ 2 * q
  rw [e, edgeR]
  generalize 2 * s * (D - C) = d
  rcases le_total 0 (lo + hi + d - L) with g | g
  · rw [max_eq_left g, max_eq_right (by linarith)]
    have := mul_le_mul_of_nonneg_left h2 g; linarith
  · rw [max_eq_right g, max_eq_left (by linarith)]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ -(lo + hi + d - L) by linarith); linarith

/-- a symmetric double sum = diagonal + 2 * (pairs `i < j`) -/
theorem sum_diag_pairs (f : Fin N → Fin N → ℝ) (h : ∀ i j, f i j = f j i) : ∑ i, ∑ j, f i j = ∑ i, f i i + 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by
  have e : ∀ i j, f i j = (if i = j then f i i else 0) + ((if i < j then f i j else 0) + if j < i then f j i else 0) := fun i j => by
    rcases lt_trichotomy i j with g | g | g
    · rw [if_neg g.ne, if_pos g, if_neg g.not_gt]; ring
    · subst g; simp
    · rw [if_neg g.ne', if_neg g.not_gt, if_pos g, h]; ring
  have s : ∑ i, ∑ j, (if j < i then f j i else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := sum_comm
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j]
  simp only [sum_add_distrib]
  rw [s, two_mul]; simp

/-- **The inequality of a leaf excludes its box.** -/
theorem leaf_real {N : ℕ} {c : ℝ} {G : Fin N → Fin N → ℝ} (hG : Code N c G) {A T b : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) (nR nV : ℕ) (R V : ℕ → Fin N → ℝ)
    (s lo hi L : Fin N → Fin N → ℝ) (hs : ∀ i j, i < j → s i j = 1 ∨ s i j = -1) (hG' : ∀ i j, i < j → 0 ≤ s i j * G i j)
    (hbox : ∀ i j, i < j → lo i j ≤ A * |G i j| ∧ A * |G i j| ≤ hi i j) (hrow : (∑ i, ∑ j, if i < j then L i j * (A * |G i j|) else 0) ≤ b)
    (C D : Fin N → Fin N → ℝ) (hC : ∀ i j, C i j = ∑ r ∈ Finset.range nR, R r i * R r j) (hD : ∀ i j, D i j = ∑ r ∈ Finset.range nV, V r i * V r j)
    (h : ∑ i, ((A - T - C i i) ^ 2 + 2 * A * D i i) + 2 * ((∑ i, ∑ j, if i < j then edgeR (s i j) (C i j) (D i j) (L i j) (lo i j) (hi i j) else 0) + b) < (N - 4) * T ^ 2) :
    False := by
  obtain ⟨y, hy⟩ := hG.rank4
  have r1 := rank_ineq A y hT (range nR) R
  have r2 := trace_ineq hA y (range nV) V
  simp only [← hy, ← hC, ← hD] at r1 r2
  have Cs : ∀ i j, C i j = C j i := fun i j => by rw [hC, hC]; exact sum_congr rfl fun _ _ => mul_comm _ _
  have Ds : ∀ i j, D i j = D j i := fun i j => by rw [hD, hD]; exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [sum_diag_pairs _ fun i j => by rw [hG.symm i j, Cs i j]; simp only [eq_comm]] at r1
  rw [sum_diag_pairs _ fun i j => by rw [hG.symm i j, Ds i j]] at r2
  simp only [if_true, hG.diag, mul_one] at r1 r2
  have k := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) =>
    (show (if i < j then (A * G i j - (if i = j then T else 0) - C i j) ^ 2 + 2 * (D i j * (A * G i j)) - L i j * (A * |G i j|) else 0) ≤
      if i < j then edgeR (s i j) (C i j) (D i j) (L i j) (lo i j) (hi i j) else 0 by
    split_ifs with g g'
    · exact absurd g' g.ne
    · rw [sub_zero]
      refine edgeR_ge (hs i j g) ?_ (hbox i j g).1 (hbox i j g).2
      have := hG' i j g
      rcases hs i j g with e | e <;> rw [e] at this ⊢
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith)]; ring
    · exact le_rfl)
  have sp : ∀ f g h : Fin N → Fin N → ℝ, (∑ i, ∑ j, if i < j then f i j + 2 * g i j - h i j else 0) =
      (∑ i, ∑ j, if i < j then f i j else 0) + 2 * (∑ i, ∑ j, if i < j then g i j else 0) - ∑ i, ∑ j, if i < j then h i j else 0 := fun f g h => by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [sp] at k
  have dg : ∑ i, ((A - T - C i i) ^ 2 + 2 * A * D i i) = ∑ i, (A - T - C i i) ^ 2 + 2 * ∑ i, D i i * A := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [dg] at h
  linarith

end LinesR4
