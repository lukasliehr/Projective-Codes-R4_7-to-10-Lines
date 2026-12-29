import LinesR4.Projection
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# The rank inequality of the contact test

Let `G = x xᵀ` and `G' = y yᵀ` be Gram matrices of vectors in `ℝ⁴`, and `Δ = G' - G`. For `xᵀ x ≥ 1` and a symmetric matrix `Z` with `Z x = 0` and `1 - Z² ≥ 0` we have `2 tr (Z Δ) ≤ tr (Δ Δ)`
(`rank_core`). `weighted_rank` is the same with a positive definite weight `M`: for `xᵀ M x ≥ 1` and `M ± Z ≥ 0` we have `2 tr (Z Δ) ≤ tr (M Δ M Δ)`.
-/

namespace LinesR4
open Matrix
open scoped MatrixOrder

variable {n : ℕ}

/-- `tr (A Wᵀ W) ≥ 0` for `A ≥ 0` -/
theorem trace_psd_mul {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) (W : Matrix (Fin k) (Fin m) ℝ) : 0 ≤ (A * (Wᵀ * W)).trace := by
  have h := (hA.mul_mul_conjTranspose_same W).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial] at h
  rwa [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]

theorem rank_core (x y : Matrix (Fin n) (Fin 4) ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) (hZs : Zᵀ = Z) (hZ : (1 - Z * Z).PosSemidef)
    (hx : (xᵀ * x - 1).PosSemidef) (hZx : Z * x = 0) :
    2 * (Z * (y * yᵀ - x * xᵀ)).trace ≤ ((y * yᵀ - x * xᵀ) * (y * yᵀ - x * xᵀ)).trace := by
  obtain ⟨Q, hs, hi, h0, ht⟩ := exists_proj n 4 fun j => yᵀ j
  have hQy : Q * y = 0 := by
    ext i j
    have := congrFun (h0 j) i
    simpa [mulVec, dotProduct, mul_apply] using this
  have hyQ : yᵀ * Q = 0 := by rw [← hs, ← transpose_mul, hQy, transpose_zero]
  have hxZ : xᵀ * Z = 0 := by rw [← hZs, ← transpose_mul, hZx, transpose_zero]
  -- the inverse of `K = xᵀ x`
  have hK : (xᵀ * x).PosDef := by
    have := (PosDef.one (n := Fin 4) (R := ℝ)).add_posSemidef hx
    rwa [add_sub_cancel] at this
  have hdet : IsUnit (xᵀ * x).det := (isUnit_iff_isUnit_det _).mp hK.isUnit
  set T := (xᵀ * x)⁻¹ with hT
  have hTK : T * (xᵀ * x) = 1 := nonsing_inv_mul _ hdet
  have hKT : (xᵀ * x) * T = 1 := mul_nonsing_inv _ hdet
  have hTs : Tᵀ = T := by rw [hT, transpose_nonsing_inv, transpose_mul, transpose_transpose]
  -- `w = xᵀ Q x` and `tr (T w) ≤ tr w ≤ tr (K w)`
  have hw : xᵀ * Q * x = (Q * x)ᵀ * (Q * x) := by rw [transpose_mul, hs, ← Matrix.mul_assoc, Matrix.mul_assoc xᵀ Q Q, hi]
  have h1T : (1 - T).PosSemidef := by
    have h1 := hx.conjTranspose_mul_mul_same T
    have h2 := posSemidef_conjTranspose_mul_self (1 - T)
    rw [conjTranspose_eq_transpose_of_trivial] at h1 h2
    have h3 := h1.add h2
    have e : Tᵀ * (xᵀ * x - 1) * T + (1 - T)ᵀ * (1 - T) = 1 - T := by
      rw [transpose_sub, transpose_one, hTs, mul_sub, hTK]; noncomm_ring
    rwa [e] at h3
  have a1 := trace_psd_mul h1T (Q * x)
  have a2 := trace_psd_mul hx (Q * x)
  rw [← hw, sub_mul, trace_sub, one_mul] at a1 a2
  -- `H = 1 - Z²` is at least the projection `x T xᵀ`
  set R := x * T * xᵀ with hR
  have hRs : Rᵀ = R := by rw [hR, transpose_mul, transpose_mul, transpose_transpose, hTs, Matrix.mul_assoc]
  have hRR : R * R = R := by
    calc R * R = x * (T * (xᵀ * x)) * T * xᵀ := by rw [hR]; simp only [Matrix.mul_assoc]
      _ = R := by rw [hTK, Matrix.mul_one]
  have hZR : Z * R = 0 := by rw [hR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hZx, Matrix.zero_mul, Matrix.zero_mul]
  have hRZ : R * Z = 0 := by rw [hR, Matrix.mul_assoc, hxZ, Matrix.mul_zero]
  have hH : (1 - Z * Z - R).PosSemidef := by
    have h1 := hZ.conjTranspose_mul_mul_same (1 - R)
    rw [conjTranspose_eq_transpose_of_trivial] at h1
    have e : (1 - R)ᵀ * (1 - Z * Z) * (1 - R) = 1 - Z * Z - R := by
      rw [transpose_sub, transpose_one, hRs]
      have : (1 - R) * (1 - Z * Z) = 1 - Z * Z - R := by
        rw [sub_mul, one_mul, mul_sub, mul_one, ← Matrix.mul_assoc, hRZ, zero_mul, sub_zero]
      rw [this, mul_sub, mul_one, sub_mul, sub_mul, one_mul, hRR, Matrix.mul_assoc, hZR, mul_zero]; abel
    rwa [e] at h1
  have hPs : (1 - Q)ᵀ * (1 - Q) = 1 - Q := by
    rw [transpose_sub, transpose_one, hs, sub_mul, one_mul, mul_sub, mul_one, hi, sub_self, sub_zero]
  have b1 := trace_psd_mul hH (1 - Q)
  rw [hPs] at b1
  have b2 : ((1 - Z * Z - R) * (1 - Q)).trace = (n : ℝ) - (Z * Z).trace - R.trace - Q.trace + (Z * Z * Q).trace + (R * Q).trace := by
    have : (1 - Z * Z - R) * (1 - Q) = 1 - Z * Z - R - Q + Z * Z * Q + R * Q := by noncomm_ring
    rw [this]; simp only [trace_add, trace_sub, trace_one, Fintype.card_fin]
  have hRt : R.trace = 4 := by
    rw [hR, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hTK, trace_one]; simp
  have hRQ : (R * Q).trace = (T * (xᵀ * Q * x)).trace := by
    rw [hR, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  -- the square of `A = x xᵀ + Z - y yᵀ`
  set A := x * xᵀ + Z - y * yᵀ with hA
  have hAs : Aᵀ = A := by simp only [hA, transpose_sub, transpose_add, transpose_mul, transpose_transpose, hZs]
  have hAQ : A * Q = x * xᵀ * Q + Z * Q := by rw [hA, sub_mul, add_mul, Matrix.mul_assoc y, hyQ, Matrix.mul_zero, sub_zero]
  clear_value A
  have c1 : (A * Q * A).trace = ((xᵀ * x) * (xᵀ * Q * x)).trace + (Z * Z * Q).trace := by
    have hQA : Q * A = Q * x * xᵀ + Q * Z := by
      have := congrArg transpose hAQ
      simpa only [transpose_add, transpose_mul, transpose_transpose, hAs, hs, hZs, Matrix.mul_assoc] using this
    have e1 : A * Q * A = (x * xᵀ * Q + Z * Q) * (Q * x * xᵀ + Q * Z) := by
      rw [← hAQ, ← hQA, Matrix.mul_assoc A Q (Q * A), ← Matrix.mul_assoc Q Q A, hi, Matrix.mul_assoc]
    have q1 : (x * xᵀ * Q * (Q * x * xᵀ)).trace = ((xᵀ * x) * (xᵀ * Q * x)).trace := by
      rw [show x * xᵀ * Q * (Q * x * xᵀ) = x * (xᵀ * (Q * Q) * x * xᵀ) by simp only [Matrix.mul_assoc], hi, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
    have q2 : (x * xᵀ * Q * (Q * Z)).trace = 0 := by
      rw [trace_mul_comm, show Q * Z * (x * xᵀ * Q) = Q * (Z * x) * (xᵀ * Q) by simp only [Matrix.mul_assoc], hZx]; simp
    have q3 : (Z * Q * (Q * x * xᵀ)).trace = 0 := by
      rw [trace_mul_comm, show Q * x * xᵀ * (Z * Q) = Q * x * (xᵀ * Z) * Q by simp only [Matrix.mul_assoc], hxZ]; simp
    have q4 : (Z * Q * (Q * Z)).trace = (Z * Z * Q).trace := by
      rw [show Z * Q * (Q * Z) = Z * (Q * Q) * Z by simp only [Matrix.mul_assoc], hi, trace_mul_comm, ← Matrix.mul_assoc]
    rw [e1, add_mul, mul_add, mul_add]
    simp only [trace_add, q1, q2, q3, q4]; ring
  have c2 : (A * Q * A).trace ≤ (A * A).trace := by
    have := (posSemidef_conjTranspose_mul_self ((1 - Q) * A)).trace_nonneg
    rw [conjTranspose_eq_transpose_of_trivial, show ((1 - Q) * A)ᵀ * ((1 - Q) * A) = A * A - A * Q * A by
      rw [transpose_mul, hAs, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ A, hPs, sub_mul, one_mul, mul_sub, ← Matrix.mul_assoc], trace_sub] at this
    linarith
  have c3 : (A * A).trace = ((y * yᵀ - x * xᵀ) * (y * yᵀ - x * xᵀ)).trace - 2 * (Z * (y * yᵀ - x * xᵀ)).trace + (Z * Z).trace := by
    have : A = Z - (y * yᵀ - x * xᵀ) := by rw [hA]; abel
    rw [this]
    generalize y * yᵀ - x * xᵀ = Δ
    have e : (Z - Δ) * (Z - Δ) = Δ * Δ - Z * Δ - Δ * Z + Z * Z := by noncomm_ring
    rw [e]; simp only [trace_add, trace_sub, trace_mul_comm Δ Z]; ring
  have : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [this] at ht
  linarith

/-- **Weighted rank inequality** -/
theorem weighted_rank (x y : Matrix (Fin n) (Fin 4) ℝ) (M Z : Matrix (Fin n) (Fin n) ℝ) (hZs : Zᵀ = Z) (hM : M.PosDef)
    (h1 : (M - Z).PosSemidef) (h2 : (M + Z).PosSemidef) (hx : (xᵀ * M * x - 1).PosSemidef) (hZx : Z * x = 0) :
    2 * (Z * (y * yᵀ - x * xᵀ)).trace ≤ (M * (y * yᵀ - x * xᵀ) * M * (y * yᵀ - x * xᵀ)).trace := by
  obtain ⟨S, hMS⟩ : ∃ S : Matrix (Fin n) (Fin n) ℝ, M = Sᵀ * S := by
    obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.posSemidef.nonneg
    exact ⟨S, by rw [hS, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]⟩
  have hdet : IsUnit S.det := by
    have h := hM.det_pos.ne'
    rw [hMS, det_mul, det_transpose] at h
    exact isUnit_iff_ne_zero.mpr fun h0 => h (by rw [h0, zero_mul])
  set U := S⁻¹ with hU
  have hUS : U * S = 1 := nonsing_inv_mul _ hdet
  have hSU : S * U = 1 := mul_nonsing_inv _ hdet
  have hSU' : Uᵀ * Sᵀ = 1 := by rw [← transpose_mul, hSU, transpose_one]
  have hUM : Uᵀ * M * U = 1 := by rw [hMS, ← Matrix.mul_assoc, hSU', one_mul, hSU]
  set W := Uᵀ * Z * U with hW
  have hWs : Wᵀ = W := by rw [hW, transpose_mul, transpose_mul, transpose_transpose, hZs, Matrix.mul_assoc]
  have k1 : (1 - W).PosSemidef := by
    have h := h1.conjTranspose_mul_mul_same U
    rwa [conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul, hUM] at h
  have k2 : (1 + W).PosSemidef := by
    have h := h2.conjTranspose_mul_mul_same U
    rwa [conjTranspose_eq_transpose_of_trivial, mul_add, add_mul, hUM] at h
  have k3 : (1 - W * W).PosSemidef := by
    have e1 := k2.conjTranspose_mul_mul_same (1 - W)
    have e2 := k1.conjTranspose_mul_mul_same (1 + W)
    rw [conjTranspose_eq_transpose_of_trivial] at e1 e2
    have h := (e1.add e2).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have e : (1 / 2 : ℝ) • ((1 - W)ᵀ * (1 + W) * (1 - W) + (1 + W)ᵀ * (1 - W) * (1 + W)) = 1 - W * W := by
      rw [transpose_sub, transpose_add, transpose_one, hWs]
      have : (1 - W) * (1 + W) * (1 - W) + (1 + W) * (1 - W) * (1 + W) = (2 : ℝ) • (1 - W * W) := by rw [two_smul]; noncomm_ring
      rw [this, smul_smul]; norm_num
    rwa [e] at h
  have k4 : ((S * x)ᵀ * (S * x) - 1).PosSemidef := by
    rwa [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc xᵀ, ← hMS]
  have k5 : W * (S * x) = 0 := by
    rw [hW, show Uᵀ * Z * U * (S * x) = Uᵀ * (Z * ((U * S) * x)) by simp only [Matrix.mul_assoc], hUS, Matrix.one_mul, hZx, Matrix.mul_zero]
  have h := rank_core (S * x) (S * y) W hWs k3 k4 k5
  have e : S * y * (S * y)ᵀ - S * x * (S * x)ᵀ = S * (y * yᵀ - x * xᵀ) * Sᵀ := by
    rw [transpose_mul, transpose_mul, mul_sub, sub_mul]; simp only [Matrix.mul_assoc]
  rw [e] at h
  generalize y * yᵀ - x * xᵀ = Δ at h ⊢
  have e1 : (W * (S * Δ * Sᵀ)).trace = (Z * Δ).trace := by
    rw [hW, show Uᵀ * Z * U * (S * Δ * Sᵀ) = Uᵀ * (Z * (U * S) * Δ * Sᵀ) by simp only [Matrix.mul_assoc], hUS, mul_one, trace_mul_comm, Matrix.mul_assoc, ← transpose_mul, hUS, transpose_one, mul_one]
  have e2 : (S * Δ * Sᵀ * (S * Δ * Sᵀ)).trace = (M * Δ * M * Δ).trace := by
    rw [trace_mul_comm, hMS, show S * Δ * Sᵀ * (S * Δ * Sᵀ) = S * (Δ * (Sᵀ * S) * Δ * Sᵀ) by simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc _ Sᵀ S, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rwa [e1, e2] at h

end LinesR4
