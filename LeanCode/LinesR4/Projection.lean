import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-!
# Projections that vanish at given vectors

For `m` vectors in `ℝⁿ` there is a symmetric matrix `Q` with `Q² = Q` and trace at least `n - m` that maps all of them to `0` (Gram-Schmidt orthogonalization).
-/

namespace LinesR4
open Matrix

theorem exists_proj (n : ℕ) : ∀ (m : ℕ) (v : Fin m → Fin n → ℝ), ∃ Q : Matrix (Fin n) (Fin n) ℝ,
    Qᵀ = Q ∧ Q * Q = Q ∧ (∀ j, Q *ᵥ v j = 0) ∧ (n : ℝ) - m ≤ Q.trace
  | 0, _ => ⟨1, transpose_one, one_mul 1, fun j => j.elim0, by simp⟩
  | m + 1, v => by
    obtain ⟨Q, hs, hi, h0, ht⟩ := exists_proj n m fun j => v j.castSucc
    set u : Fin n → ℝ := Q *ᵥ v (Fin.last m) with hu
    have hQu : Q *ᵥ u = u := by rw [hu, mulVec_mulVec, hi]
    have huQ : u ᵥ* Q = u := by rw [← mulVec_transpose, hs, hQu]
    have hdot : ∀ w : Fin n → ℝ, u ⬝ᵥ w = v (Fin.last m) ⬝ᵥ Q *ᵥ w := fun w => by
      rw [hu, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
    by_cases hz : u = 0
    · refine ⟨Q, hs, hi, fun j => ?_, by push_cast; linarith⟩
      induction j using Fin.lastCases with
      | last => exact hz
      | cast j => exact h0 j
    · have hpos : u ⬝ᵥ u ≠ 0 := fun h => hz (dotProduct_self_eq_zero.mp h)
      set s := u ⬝ᵥ u with hsdef
      have hQq : Q * vecMulVec u u = vecMulVec u u := by rw [mul_vecMulVec, hQu]
      have hqQ : vecMulVec u u * Q = vecMulVec u u := by rw [vecMulVec_mul, huQ]
      have hqq : vecMulVec u u * vecMulVec u u = s • vecMulVec u u := by
        rw [vecMulVec_mul_vecMulVec, ← hsdef, vecMulVec_smul]
      refine ⟨Q - s⁻¹ • vecMulVec u u, ?_, ?_, fun j => ?_, ?_⟩
      · rw [transpose_sub, transpose_smul, transpose_vecMulVec, hs]
      · rw [sub_mul, mul_sub, mul_sub, hi, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, hQq, hqQ, hqq, inv_smul_smul₀ hpos]
        abel
      · rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec, hdot]
        induction j using Fin.lastCases with
        | last =>
          rw [← hdot, ← hu]
          have : u ⬝ᵥ v (Fin.last m) = s := by
            rw [hsdef, hdot u, hQu, dotProduct_comm]
          rw [this]; simp [smul_smul, hpos]
        | cast j => rw [h0 j]; simp
      · rw [trace_sub, trace_smul, trace_vecMulVec, ← hsdef, smul_eq_mul, inv_mul_cancel₀ hpos]
        push_cast; linarith

end LinesR4
