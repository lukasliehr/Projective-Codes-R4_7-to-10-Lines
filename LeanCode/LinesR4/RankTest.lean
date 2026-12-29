import LinesR4.Projection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The rank test and the trace test

Let `X` be a nonnegative multiple of the Gram matrix of `N` vectors in `ℝ⁴`. Its rank is at most four, so that `|X - t - C|² ≥ (N - 4) t²` for every `t ≥ 0` and every positive semidefinite
matrix `C = ∑ r rᵀ`, where `|·|²` is the sum of the squares of the entries. Moreover `tr (D X) ≥ 0` for `D = ∑ v vᵀ`. These two inequalities exclude the boxes of the search.
-/

namespace LinesR4
open Matrix Finset

theorem trace_mul_transpose_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ (A * Aᵀ).trace := by
  simp only [trace, diag_apply, mul_apply, transpose_apply]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _

theorem rank_ineq {N : ℕ} {ι : Type*} (a : ℝ) (y : Fin N → Fin 4 → ℝ) {t : ℝ} (ht : 0 ≤ t) (s : Finset ι) (R : ι → Fin N → ℝ) :
    ((N : ℝ) - 4) * t ^ 2 ≤ ∑ i, ∑ j, (a * (∑ k, y i k * y j k) - (if i = j then t else 0) - ∑ r ∈ s, R r i * R r j) ^ 2 := by
  obtain ⟨Q, hs, hi, h0, hQ⟩ := exists_proj N 4 fun k i => y i k
  set v : Fin 4 → Fin N → ℝ := fun k i => y i k with hv
  set C : Matrix (Fin N) (Fin N) ℝ := ∑ r ∈ s, vecMulVec (R r) (R r) with hC
  set A : Matrix (Fin N) (Fin N) ℝ := a • (∑ k, vecMulVec (v k) (v k)) - t • 1 - C with hA
  have e0 : ∀ i j, A i j = a * (∑ k, y i k * y j k) - (if i = j then t else 0) - ∑ r ∈ s, R r i * R r j := fun i j => by
    simp only [hA, hC, sub_apply, smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul, one_apply, mul_ite, mul_one, mul_zero, hv]
  have e1 : ∑ i, ∑ j, (a * (∑ k, y i k * y j k) - (if i = j then t else 0) - ∑ r ∈ s, R r i * R r j) ^ 2 = (A * Aᵀ).trace := by
    simp only [trace, diag_apply, mul_apply, transpose_apply, ← e0]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sq _
  have hvQ : ∀ k, v k ᵥ* Q = 0 := fun k => by rw [← mulVec_transpose, hs]; exact h0 k
  have hAQ : A * Q = -(t • Q + C * Q) := by
    rw [hA, sub_mul, sub_mul, smul_mul_assoc, sum_mul, sum_eq_zero fun k _ => ?_, smul_zero, smul_mul_assoc, one_mul]
    · abel
    · rw [vecMulVec_mul, hvQ, vecMulVec_zero]
  have hCt : Cᵀ = C := by rw [hC, transpose_sum]; exact sum_congr rfl fun r _ => transpose_vecMulVec _ _
  have e2 : (A * Aᵀ).trace = (A * Q * (A * Q)ᵀ).trace + (A * (1 - Q) * (A * (1 - Q))ᵀ).trace := by
    have t1 : (A * Q)ᵀ = Q * Aᵀ := by rw [transpose_mul, hs]
    have t2 : (A * (1 - Q))ᵀ = (1 - Q) * Aᵀ := by rw [transpose_mul, transpose_sub, transpose_one, hs]
    rw [← trace_add, t1, t2]; congr 1
    calc A * Aᵀ = A * (Q + (1 - Q)) * Aᵀ := by rw [add_sub_cancel, mul_one]
      _ = A * (Q * Q + (1 - Q) * (1 - Q)) * Aᵀ := by
        rw [show (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q by noncomm_ring, hi]; congr 2; abel
      _ = _ := by noncomm_ring
  have e3 : (A * Q * (A * Q)ᵀ).trace = t ^ 2 * Q.trace + 2 * t * (C * Q).trace + (C * Q * (C * Q)ᵀ).trace := by
    have h1 : (Q * (C * Q)ᵀ).trace = (C * Q).trace := by
      rw [transpose_mul, hs, hCt, ← mul_assoc, hi, trace_mul_comm]
    have h2 : (C * Q * Q).trace = (C * Q).trace := by rw [mul_assoc, hi]
    rw [hAQ, transpose_neg, neg_mul_neg, transpose_add, transpose_smul, hs, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, hi, trace_smul, trace_smul, trace_smul, trace_smul, h1, h2]
    simp only [smul_eq_mul]; ring
  have e4 : 0 ≤ (C * Q).trace := by
    rw [hC, sum_mul, trace_sum]
    refine sum_nonneg fun r _ => ?_
    rw [vecMulVec_mul, trace_vecMulVec]
    have : R r ᵥ* Q = (R r ᵥ* Q) ᵥ* Q := by rw [vecMul_vecMul, hi]
    rw [this, dotProduct_comm, ← dotProduct_mulVec, ← mulVec_transpose, hs]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  rw [e1, e2, e3]
  have h5 := trace_mul_transpose_nonneg (C * Q)
  have h6 := trace_mul_transpose_nonneg (A * (1 - Q))
  have h7 : t ^ 2 * ((N : ℝ) - 4) ≤ t ^ 2 * Q.trace := mul_le_mul_of_nonneg_left (by simpa using hQ) (sq_nonneg t)
  have h8 := mul_nonneg (mul_nonneg zero_le_two ht) e4
  linarith

theorem sum_swap3 {N : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Fin N → Fin N → ℝ) :
    ∑ i, ∑ j, ∑ r ∈ s, g r i j = ∑ r ∈ s, ∑ i, ∑ j, g r i j :=
  (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

theorem trace_ineq {N : ℕ} {ι : Type*} {a : ℝ} (ha : 0 ≤ a) (y : Fin N → Fin 4 → ℝ) (s : Finset ι) (V : ι → Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, (∑ r ∈ s, V r i * V r j) * (a * ∑ k, y i k * y j k) := by
  have e : ∀ i j, (∑ r ∈ s, V r i * V r j) * (a * ∑ k, y i k * y j k) = ∑ r ∈ s, ∑ k, a * ((V r i * y i k) * (V r j * y j k)) := fun i j => by
    rw [mul_sum, sum_mul]; refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [sum_swap3]
  refine sum_nonneg fun r _ => ?_
  rw [sum_swap3 univ]
  refine sum_nonneg fun k _ => ?_
  have : ∑ i, ∑ j, a * ((V r i * y i k) * (V r j * y j k)) = a * (∑ i, V r i * y i k) ^ 2 := by
    rw [sq, sum_mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_sum]
  rw [this]; exact mul_nonneg ha (sq_nonneg _)

end LinesR4
