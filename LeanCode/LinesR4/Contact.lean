import LinesR4.ContactSound
import LinesR4.ContactPairs
import LinesR4.Table

/-!
# The contact test

If the checker accepts a certificate for the integer tables of a configuration, then every Gram matrix of lines in its contact neighbourhood is equal to that of the configuration (`near_refG`).
-/

namespace LinesR4.LocalK
open CAP CAP.NumberField CAP.PSD Finset Matrix

variable (c : Cert)

/-- the pairs `(fs e, sn e)`, `e < h`, are the pairs `p < q < n`, each once -/
structure Cert.Pairs : Prop where
  lt : ∀ e < c.h, slot 4 c.fs e < slot 4 c.sn e ∧ slot 4 c.sn e < c.n
  inj : ∀ e < c.h, ∀ f < c.h, slot 4 c.fs e = slot 4 c.fs f → slot 4 c.sn e = slot 4 c.sn f → e = f
  sur : ∀ q < c.n, ∀ p < q, ∃ e < c.h, slot 4 c.fs e = p ∧ slot 4 c.sn e = q

/-- what is left of `check = true` -/
structure Cert.Ok : Prop where
  S0 : (0 : ℝ) < c.S
  z0 : (0 : ℝ) < c.z
  τd0 : (0 : ℝ) < c.τd
  uv0 : (0 : ℝ) < c.u * c.v
  γ0 : (0 : ℝ) < c.γ
  D : c.rD.PosDef
  ref : RefOk c
  plus : (((c.z : ℝ) * c.z) • c.rM + c.rB * c.rL * c.rBᵀ).PosDef
  minus : (((c.z : ℝ) * c.z) • c.rM - c.rB * c.rL * c.rBᵀ).PosDef
  col : ∀ a < c.m, slot 4 c.ca a < c.k ∧ slot 4 c.cb a < c.k
  fin : ∃ Ws, c.final Ws = true ∧ ∀ e < c.h, ∃ H, Good c (nth [] Ws (slot 8 c.ty e)) H

theorem ok_of_check (h : c.check = true) : c.Ok := by
  unfold Cert.check at h
  simp only [Bool.and_eq_true, tab2_frc, bhb_eq] at h
  obtain ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7, h8, ⟨⟨h9, h10⟩, h11⟩, h12⟩ := h
  have hLt : c.rLᵀ = c.rL := by ext i j; simp only [Cert.rL, transpose_apply, of_apply, Lq_comm c j i]
  have hZ : ∀ p q : Fin c.n, qv c.d (nth zQ (nth [] ((List.range c.n).map fun p => (List.range c.n).map (bhV c.d c.k c.Bq c.Lq p)) p) q) = (c.rB * c.rL * c.rBᵀ) p q := by
    intro p q
    rw [nth_map _ _ p.isLt, nth_map _ _ q.isLt, qv_bhV]
    change (c.rB * c.rLᵀ * c.rBᵀ) p q = _
    rw [hLt]
  have hZs : ∀ p q, (c.rB * c.rL * c.rBᵀ) p q = (c.rB * c.rL * c.rBᵀ) q p := by
    intro p q
    have : (c.rB * c.rL * c.rBᵀ)ᵀ = c.rB * c.rL * c.rBᵀ := by rw [transpose_mul, transpose_mul, transpose_transpose, hLt, Matrix.mul_assoc]
    conv_lhs => rw [← this]
    rfl
  have hZ' : ∀ p q : Fin c.n, qv c.d (nth zQ (nth [] ((List.range c.n).map fun p => (List.range c.n).map (bhV c.d c.k c.Bq c.Lq p)) (min p q : ℕ)) (max p q : ℕ)) = (c.rB * c.rL * c.rBᵀ) p q := by
    intro p q
    rcases le_total (p : ℕ) q with hpq | hpq
    · rw [min_eq_left hpq, max_eq_right hpq, hZ]
    · rw [min_eq_right hpq, max_eq_left hpq, hZ, hZs]
  refine ⟨by exact_mod_cast Nat.le_of_ble_eq_true h1, by exact_mod_cast Nat.le_of_ble_eq_true h2, by exact_mod_cast Nat.le_of_ble_eq_true h3,
    by exact_mod_cast Nat.le_of_ble_eq_true h4, by exact_mod_cast Nat.le_of_ble_eq_true h5, ?_, refOk_sound c h7, ?_, ?_, ?_, ?_⟩
  · convert (pd_sound h6).posDef using 1
    ext i j; simp only [Cert.rD, of_apply, Dq_minmax]
  · convert (pd_sound h8).posDef using 1
    ext i j; simp only [of_apply, qv_add, qv_mul, qv_nat, hZ', Mq_minmax, Matrix.add_apply, Matrix.smul_apply, Cert.rM, smul_eq_mul, Nat.mul_eq]; push_cast; ring
  · convert (pd_sound h9).posDef using 1
    ext i j; simp only [of_apply, qv_sub, qv_mul, qv_nat, hZ', Mq_minmax, Matrix.sub_apply, Matrix.smul_apply, Cert.rM, smul_eq_mul, Nat.mul_eq]; push_cast; ring
  · intro a ha
    have := allN_sound h11 a ha
    rw [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  · obtain ⟨Ws, h13, h14⟩ := types_sound c c.As _ 1 (fun u hu => ⟨c.rL, hLt, by rw [sub_self]; exact PosSemidef.zero, fun r s => by
      obtain rfl : u = 0 := by omega
      exact hZ r s⟩) h12
    exact ⟨Ws, h13, fun e he => h14 _ (by have := Nat.le_of_ble_eq_true (allN_sound h10 e he); omega)⟩

/-! ## The compound term -/

theorem lam_swap (p r a : ℕ) : qv c.d (c.lam p r a) = - qv c.d (c.lam r p a) := by
  unfold Cert.lam; simp only [qv_sub, qv_mul]; ring

theorem cmp_swap (p r q s : ℕ) : c.cmp p r q s = c.cmp r p s q := by
  unfold Cert.cmp
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [lam_swap c p r, lam_swap c q s]; ring

theorem cmp_symm (p r q s : ℕ) : c.cmp p r q s = c.cmp q s p r := by
  unfold Cert.cmp
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [Dq_comm]; ring

/-- **Soundness**: if the checker accepts the data and the tables are those of the reference, the contact test holds. -/
theorem near_of_check {cc τ : ℝ} {G₀ : Fin c.n → Fin c.n → ℝ} {S : Fin c.n → Fin c.n → ℤ} (hc : c.check = true) (hp : c.Pairs)
    (hG : ∀ p q : Fin c.n, qv c.d (sq c.w c.G (c.n * p + q)) = c.v * G₀ p q) (hSs : ∀ p q, S p q = S q p) (hS0 : ∀ p, S p p = 0) (hG1 : ∀ p, G₀ p p = 1)
    (hSc : ∀ p q, S p q = 0 ∨ (S p q = 1 ∨ S p q = -1) ∧ G₀ p q = S p q * cc) (hSt : ∀ p q : Fin c.n, ∀ e < c.h, slot 4 c.fs e = p → slot 4 c.sn e = q → qv c.d (c.tq e) = -S p q)
    (hτ : c.τd * τ = c.τn) : Near cc G₀ S τ := by
  intro G hGc hgap
  obtain ⟨hs, hz, hd, huv, hγ, hD, href, hP, hN, hcol, Ws, hfin, hW⟩ := ok_of_check c hc
  obtain ⟨y', hy⟩ := hGc.rank4
  have hv : (c.v : ℝ) ≠ 0 := fun h => by rw [h, mul_zero] at huv; exact lt_irrefl _ huv
  have hu : (c.u : ℝ) ≠ 0 := fun h => by rw [h, zero_mul] at huv; exact lt_irrefl _ huv
  -- the vectors
  set y : Matrix (Fin c.n) (Fin 4) ℝ := of y' with hyd
  have hyG : ∀ p q, (y * yᵀ) p q = G p q := fun p q => by rw [hy]; rfl
  set ρ : Fin 4 → ℝ := fun j => Real.sqrt (c.rE j / (c.u * c.v)) with hρ
  have hρ2 : ∀ j, ρ j * ρ j = c.rE j / (c.u * c.v) := fun j => Real.mul_self_sqrt (div_pos (href.pos j) huv).le
  set x : Matrix (Fin c.n) (Fin 4) ℝ := of fun p j => c.rX p j * ρ j with hxd
  have hxG : ∀ p q, (x * xᵀ) p q = G₀ p q := fun p q => by
    have h1 := href.gram p q
    rw [hG] at h1
    have h2 : (x * xᵀ) p q = (∑ j : Fin 4, c.rX p j * c.rE j * c.rX q j) / (c.u * c.v) := by
      rw [mul_apply, sum_div]
      refine sum_congr rfl fun j _ => ?_
      simp only [hxd, transpose_apply, of_apply]
      calc c.rX p j * ρ j * (c.rX q j * ρ j) = c.rX p j * c.rX q j * (ρ j * ρ j) := by ring
        _ = _ := by rw [hρ2]; ring
    rw [h2, h1]; field_simp
  have hΔ : ∀ p q, (y * yᵀ - x * xᵀ) p q = G p q - G₀ p q := fun p q => by rw [Matrix.sub_apply, hyG, hxG]
  have hxB : xᵀ * c.rB = 0 := by
    ext j i
    have := href.ker i j
    simp only [mul_apply, transpose_apply, hxd, of_apply, Matrix.zero_apply]
    calc _ = ρ j * ∑ p, c.rB p i * c.rX p j := by rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
      _ = 0 := by rw [this, mul_zero]
  -- the scaled matrices
  have hrM : c.rM.PosDef := by
    have h := (hP.add hN).smul (show (0 : ℝ) < 1 / (2 * (c.z * c.z)) by positivity)
    convert h using 1
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; field_simp; ring
  set M : Matrix (Fin c.n) (Fin c.n) ℝ := (1 / (c.S : ℝ)) • c.rM with hMd
  have hM : M.PosDef := hrM.smul (show (0 : ℝ) < 1 / c.S by positivity)
  set ℓ : ℝ := 1 / (c.S * (c.z * c.z)) with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hBL : c.rB * (ℓ • c.rL) * c.rBᵀ = ℓ • (c.rB * c.rL * c.rBᵀ) := by rw [Matrix.mul_smul, Matrix.smul_mul]
  have h1 : (M - c.rB * (ℓ • c.rL) * c.rBᵀ).PosSemidef := by
    convert (hN.smul hℓ0).posSemidef using 1
    rw [hBL, smul_sub, smul_smul, hMd]; congr 2; rw [hℓ]; field_simp
  have h2 : (M + c.rB * (ℓ • c.rL) * c.rBᵀ).PosSemidef := by
    convert (hP.smul hℓ0).posSemidef using 1
    rw [hBL, smul_add, smul_smul, hMd]; congr 2; rw [hℓ]; field_simp
  have hframe : (xᵀ * M * x - 1).PosSemidef := by
    have h := (href.frame.posSemidef.conjTranspose_mul_mul_same (diagonal ρ)).smul (show (0 : ℝ) ≤ 1 / (c.γ * c.S) by positivity)
    convert h using 1
    have hxR : x = c.rX * diagonal ρ := by ext p j; simp only [hxd, of_apply, mul_diagonal]
    have e : xᵀ * M * x = (1 / (c.S : ℝ)) • (diagonal ρ * (c.rXᵀ * c.rM * c.rX) * diagonal ρ) := by
      rw [hxR, hMd, transpose_mul, diagonal_transpose, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    rw [e, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul, of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have e1 := href.inv i
      have e2 := hρ2 i
      rw [if_pos rfl, if_pos rfl]
      have e3 : ρ i * ρ i * qv c.d (sq c.w c.J i) = c.γ := by rw [e2, div_mul_eq_mul_div, e1, mul_div_assoc, div_self huv.ne', mul_one]
      field_simp
      linear_combination (c.S : ℝ) * e3
    · rw [if_neg hij, if_neg hij]; field_simp; ring
  -- the matrices `H = L - A` of the pairs
  have hLt : c.rLᵀ = c.rL := by ext i j; simp only [Cert.rL, transpose_apply, of_apply, Lq_comm c j i]
  have hW' : ∀ e, ∃ H : Matrix (Fin c.k) (Fin c.k) ℝ, Hᵀ = H ∧ (c.rL - H).PosSemidef ∧ (e < c.h → ∀ r s : Fin c.n, qv c.d (nth zQ (nth [] (nth [] Ws (slot 8 c.ty e)) r) s) = (c.rB * H * c.rBᵀ) r s) := by
    intro e
    by_cases he : e < c.h
    · obtain ⟨H, h3, h4, h5⟩ := hW e he; exact ⟨H, h3, h4, fun _ => h5⟩
    · exact ⟨c.rL, hLt, by rw [sub_self]; exact PosSemidef.zero, fun h => absurd h he⟩
  choose Hf hf1 hf2 hf3 using hW'
  have hWs : ∀ e r s, (c.rB * Hf e * c.rBᵀ) r s = (c.rB * Hf e * c.rBᵀ) s r := by
    intro e r s
    have : (c.rB * Hf e * c.rBᵀ)ᵀ = c.rB * Hf e * c.rBᵀ := by rw [transpose_mul, transpose_mul, transpose_transpose, hf1, Matrix.mul_assoc]
    conv_lhs => rw [← this]
    rfl
  -- the number of a pair
  classical
  set idx : Fin c.n → Fin c.n → ℕ := fun p q => if h : ∃ e, e < c.h ∧ ((slot 4 c.fs e = p ∧ slot 4 c.sn e = q) ∨ (slot 4 c.fs e = q ∧ slot 4 c.sn e = p)) then h.choose else c.h with hidx
  have idx_eq : ∀ e < c.h, ∀ p q : Fin c.n, slot 4 c.fs e = p → slot 4 c.sn e = q → idx p q = e ∧ idx q p = e := by
    intro e he p q hp1 hq1
    have hlt := (hp.lt e he).1
    have h3 : ∃ e, e < c.h ∧ ((slot 4 c.fs e = p ∧ slot 4 c.sn e = q) ∨ (slot 4 c.fs e = q ∧ slot 4 c.sn e = p)) := ⟨e, he, .inl ⟨hp1, hq1⟩⟩
    have h4 : ∃ e, e < c.h ∧ ((slot 4 c.fs e = q ∧ slot 4 c.sn e = p) ∨ (slot 4 c.fs e = p ∧ slot 4 c.sn e = q)) := ⟨e, he, .inr ⟨hp1, hq1⟩⟩
    constructor
    · simp only [hidx, dif_pos h3]
      obtain ⟨h5, h6 | h6⟩ := h3.choose_spec
      · exact hp.inj _ h5 _ he (h6.1.trans hp1.symm) (h6.2.trans hq1.symm)
      · have := (hp.lt _ h5).1; omega
    · simp only [hidx, dif_pos h4]
      obtain ⟨h5, h6 | h6⟩ := h4.choose_spec
      · have := (hp.lt _ h5).1; omega
      · exact hp.inj _ h5 _ he (h6.1.trans hp1.symm) (h6.2.trans hq1.symm)
  set a : Fin c.m → Fin c.k × Fin c.k := fun a => (⟨slot 4 c.ca a, (hcol a a.isLt).1⟩, ⟨slot 4 c.cb a, (hcol a a.isLt).2⟩) with had
  set t : Fin c.n → Fin c.n → ℝ := fun p q => -(S p q : ℝ) with htd
  have hts : ∀ p q, t p q = t q p := fun p q => by simp only [htd, hSs p q]
  have ht0 : ∀ p q, t p q * (y * yᵀ - x * xᵀ) p q = |(S p q : ℝ)| * cc - S p q * G p q := by
    intro p q
    rw [hΔ]
    rcases hSc p q with h | ⟨h | h, h'⟩
    · simp [htd, h]
    · simp only [htd, h', h]; norm_num
    · simp only [htd, h', h]; norm_num; ring
  have ht : ∀ p q, 0 ≤ t p q * (y * yᵀ - x * xᵀ) p q := by
    intro p q
    rw [ht0]
    rcases hSc p q with h | ⟨h, -⟩
    · simp [h]
    · have hpq : p ≠ q := fun e => by subst e; rw [hS0] at h; omega
      have := abs_le.mp (hGc.coh p q hpq)
      rcases h with h | h <;> rw [h] <;> norm_num <;> linarith
  have hT : ∑ p, ∑ q, t p q * (y * yᵀ - x * xᵀ) p q ≤ 2 * τ := by
    simp only [ht0]; exact hgap
  set C : Fin c.n → Fin c.n → Fin c.n → Fin c.n → ℝ := fun p q r s => qv c.d (c.Cq (idx p q) (idx r s)) / (2 * c.S) with hCd
  have hC : ∀ p q r s, 0 ≤ C p q r s := fun p q r s => div_nonneg (by rw [Cert.Cq, qv_nat]; exact Nat.cast_nonneg _) (by positivity)
  set δ : ℝ := 1 / (c.S * (c.z * c.z * (c.z * c.z))) with hδ
  have hDd : (δ • c.rD).PosSemidef := (hD.smul (show 0 < δ by positivity)).posSemidef
  have hform := form_nonpos (x := x) (y := y) (τ := τ) (H := fun p q => ℓ • Hf (idx p q)) (t := t) (C := C) a hxB (by rw [transpose_smul, hLt]) hM h1 h2 hframe
    (fun p q => by rw [← smul_sub]; exact (hf2 _).smul hℓ0.le) hC hDd ht hT
  -- the form on the pairs
  have hfs : ∀ e < c.h, slot 4 c.fs e < c.n := fun e he => (hp.lt e he).1.trans (hp.lt e he).2
  have hsn : ∀ e < c.h, slot 4 c.sn e < c.n := fun e he => (hp.lt e he).2
  obtain ⟨g, hg1, hg2⟩ := final_sound c hfs hsn hfin
  set P : Fin c.h → Fin c.n := fun e => ⟨slot 4 c.fs e, hfs e e.isLt⟩ with hPd
  set Q : Fin c.h → Fin c.n := fun e => ⟨slot 4 c.sn e, hsn e e.isLt⟩ with hQd
  set κ := kappa τ M c.rB (fun p q => ℓ • Hf (idx p q)) t C (δ • c.rD) a with hκ
  set K : ℝ := c.S * c.S * (c.z * c.z * (c.z * c.z)) * c.τd with hK
  have hK0 : 0 < K := by positivity
  have val : ∀ p q r s, K * κ p q r s = c.S * (c.z * c.z * c.τd) * (t p q * (c.rB * Hf (idx p q) * c.rBᵀ) r s) - c.τn * (c.z * c.z * (c.z * c.z)) * (qv c.d (c.Mq p r) * qv c.d (c.Mq q s))
      - c.S * c.τd * (c.z * c.z * (c.z * c.z) * (t p q * t r s * qv c.d (c.Cq (idx p q) (idx r s))) / 2 + c.cmp p r q s) := by
    intro p q r s
    have e1 : (c.rB * (ℓ • Hf (idx p q)) * c.rBᵀ) r s = ℓ * (c.rB * Hf (idx p q) * c.rBᵀ) r s := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
    have e2 : ∑ i, ∑ j, (δ • c.rD) i j * (minor2 c.rB (a i) p r * minor2 c.rB (a j) q s) = δ * c.cmp p r q s := by
      rw [Cert.cmp, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Cert.rD, of_apply, minor2, Cert.rB, had, Cert.lam, qv_sub, qv_mul]; ring
    rw [hκ]; unfold kappa
    rw [e1, e2, ← hτ]
    simp only [hMd, Matrix.smul_apply, smul_eq_mul, Cert.rM, of_apply, hCd, hK, hℓ, hδ]
    field_simp
    ring
  have key : ∀ e f : Fin c.h, (e : ℕ) ≤ f → K * ((κ (P e) (Q e) (P f) (Q f) + κ (Q e) (P e) (P f) (Q f) + κ (P e) (Q e) (Q f) (P f) + κ (Q e) (P e) (Q f) (P f))
      + (κ (P f) (Q f) (P e) (Q e) + κ (Q f) (P f) (P e) (Q e) + κ (P f) (Q f) (Q e) (P e) + κ (Q f) (P f) (Q e) (P e))) = 4 * g e f := by
    intro e f hef
    obtain ⟨i1, i2⟩ := idx_eq e e.isLt (P e) (Q e) rfl rfl
    obtain ⟨j1, j2⟩ := idx_eq f f.isLt (P f) (Q f) rfl rfl
    have t1 : qv c.d (c.tq e) = t (P e) (Q e) := hSt (P e) (Q e) e e.isLt rfl rfl
    have t2 : qv c.d (c.tq f) = t (P f) (Q f) := hSt (P f) (Q f) f f.isLt rfl rfl
    rw [hg2 e e.isLt f f.isLt hef (P e) (Q e) (P f) (Q f) rfl rfl rfl rfl, t1, t2, hf3 e e.isLt (P f) (Q f), hf3 f f.isLt (P e) (Q e)]
    simp only [mul_add, val, i1, i2, j1, j2]
    rw [hts (Q e) (P e), hts (Q f) (P f), hWs e (Q f) (P f), hWs f (Q e) (P e), Mq_comm c (P f) (P e), Mq_comm c (Q f) (Q e), Mq_comm c (Q f) (P e), Mq_comm c (P f) (Q e), Cq_comm c f e,
      cmp_symm c (Q e) (P f) (P e) (Q f), cmp_symm c (Q e) (Q f) (P e) (P f), cmp_swap c (P f) (P e) (Q f) (Q e), cmp_swap c (Q f) (P e) (P f) (Q e), cmp_swap c (P f) (Q e) (Q f) (P e), cmp_swap c (Q f) (Q e) (P f) (P e),
      cmp_symm c (Q e) (P f) (P e) (Q f), cmp_symm c (Q e) (Q f) (P e) (P f)]
    ring
  have hlt : ∀ e, P e < Q e := fun e => (hp.lt e e.isLt).1
  have hinj : ∀ e f, P e = P f → Q e = Q f → e = f := fun e f h3 h4 => Fin.ext (hp.inj e e.isLt f f.isLt (Fin.ext_iff.mp h3) (Fin.ext_iff.mp h4))
  have hsur : ∀ p q, p < q → ∃ e, P e = p ∧ Q e = q := fun p q hpq => by
    obtain ⟨e, he, h3, h4⟩ := hp.sur q q.isLt p hpq
    exact ⟨⟨e, he⟩, Fin.ext h3, Fin.ext h4⟩
  set Δ := y * yᵀ - x * xᵀ with hΔd
  have hΔs : ∀ p q, Δ p q = Δ q p := fun p q => by
    rw [hΔ, hΔ, hGc.symm p q, ← hxG, ← hxG]; congr 1
    simp only [mul_apply, transpose_apply, mul_comm (x q _)]
  have hΔ0 : ∀ p, Δ p p = 0 := fun p => by rw [hΔ, hGc.diag, hG1, sub_self]
  rw [form_pairs P Q hlt hinj hsur κ Δ hΔs hΔ0] at hform
  set X : Fin c.h → ℝ := fun e => Δ (P e) (Q e) with hX
  have hX0 : X = 0 := by
    by_contra hne
    have h3 := hg1 X hne
    set br : Fin c.h → Fin c.h → ℝ := fun e f => κ (P e) (Q e) (P f) (Q f) + κ (Q e) (P e) (P f) (Q f) + κ (P e) (Q e) (Q f) (P f) + κ (Q e) (P e) (Q f) (P f) with hbr
    have h4 : ∀ e f : Fin c.h, K * (br e f + br f e) = 4 * g (min e f : ℕ) (max e f : ℕ) := by
      intro e f
      rcases le_total (e : ℕ) f with hef | hef
      · rw [min_eq_left hef, max_eq_right hef]; exact key e f hef
      · rw [min_eq_right hef, max_eq_left hef, add_comm]; exact key f e hef
    have h5 : ∑ e, ∑ f, br e f * (X e * X f) = ∑ e, ∑ f, br f e * (X e * X f) := by
      rw [sum_comm]; exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring
    have h6 : 4 * ∑ e : Fin c.h, ∑ f : Fin c.h, g (min e f : ℕ) (max e f : ℕ) * (X e * X f) = K * (∑ e, ∑ f, br e f * (X e * X f) + ∑ e, ∑ f, br f e * (X e * X f)) := by
      rw [← sum_add_distrib, mul_sum, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_add_distrib, mul_sum, mul_sum]
      exact sum_congr rfl fun f _ => by linear_combination (-(X e * X f)) * h4 e f
    rw [← h5] at h6
    have h7 : ∑ e, ∑ f, br e f * (X e * X f) ≤ 0 := hform
    nlinarith
  have hall : ∀ p q, Δ p q = 0 := by
    intro p q
    rcases lt_trichotomy p q with h | h | h
    · obtain ⟨e, rfl, rfl⟩ := hsur p q h
      exact congrFun hX0 e
    · subst h; exact hΔ0 p
    · obtain ⟨e, rfl, rfl⟩ := hsur q p h
      rw [hΔs]; exact congrFun hX0 e
  funext p q
  have := hall p q
  rw [hΔ] at this; linarith

/-! ## The link with the integer tables of the references -/

/-- the tables of the certificate are those of the reference `G₀ = P / 3 + Q cc`, where `√d = c₁ cc + 1` and `v = 3 c₁` -/
def Cert.Link {n : ℕ} (P Q S : Fin n → Fin n → ℤ) (c₁ : ℕ) : Prop :=
  c.v = 3 * c₁ ∧ ∀ p q : Fin n, (slot c.w c.G (2 * (n * p + q)) : ℤ) = 2 ^ (c.w - 1) + c₁ * P p q - 3 * Q p q ∧ (slot c.w c.G (2 * (n * p + q) + 1) : ℤ) = 2 ^ (c.w - 1) + 3 * Q p q ∧
    S p q = S q p ∧ ∀ e < c.h, slot 4 c.fs e = p → slot 4 c.sn e = q → (slot 4 c.t e : ℤ) = 1 - S p q

instance {n : ℕ} (P Q S : Fin n → Fin n → ℤ) (c₁ : ℕ) : Decidable (c.Link P Q S c₁) := by unfold Cert.Link; infer_instance

instance : Decidable c.Pairs :=
  decidable_of_iff ((∀ e < c.h, slot 4 c.fs e < slot 4 c.sn e ∧ slot 4 c.sn e < c.n) ∧
      (∀ e < c.h, ∀ f < c.h, slot 4 c.fs e = slot 4 c.fs f → slot 4 c.sn e = slot 4 c.sn f → e = f) ∧ ∀ q < c.n, ∀ p < q, ∃ e < c.h, slot 4 c.fs e = p ∧ slot 4 c.sn e = q)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem near_refG {n : ℕ} (hn : c.n = n) {P Q S : Fin n → Fin n → ℤ} {c₁ : ℕ} {cc τ : ℝ} (hc : c.check = true) (hp : c.Pairs) (hT : TabOk S P Q) (hL : c.Link P Q S c₁)
    (hd : Real.sqrt c.d = c₁ * cc + 1) (hτ : c.τd * τ = c.τn) : Near cc (refG P Q cc) S τ := by
  subst hn
  obtain ⟨hv, hL⟩ := hL
  have hβ : Nat.shiftLeft 1 (c.w - 1) = 2 ^ (c.w - 1) := Nat.one_shiftLeft _
  have ne : ∀ p q, S p q ≠ 0 → p ≠ q := fun p q h e => h (by have := hT p q; rw [if_pos e] at this; exact this.2.2)
  refine near_of_check c hc hp (fun p q => ?_) (fun p q => (hL p q).2.2.1) (fun p => ?_) (fun p => ?_) (fun p q => ?_) (fun p q e he h1 h2 => ?_) hτ
  · obtain ⟨h1, h2, -⟩ := hL p q
    have h1' : (slot c.w c.G (2 * (c.n * p + q)) : ℝ) = 2 ^ (c.w - 1) + c₁ * P p q - 3 * Q p q := by exact_mod_cast h1
    have h2' : (slot c.w c.G (2 * (c.n * p + q) + 1) : ℝ) = 2 ^ (c.w - 1) + 3 * Q p q := by exact_mod_cast h2
    simp only [qv, sq, hβ, Nat.sub_eq, Nat.mul_eq, Nat.succ_eq_add_one, cast_tsub, h1', h2', hv, hd, refG]
    push_cast; ring
  · have := hT p p; rw [if_pos rfl] at this; exact this.2.2
  · have := hT p p; rw [if_pos rfl] at this; simp [refG, this.1, this.2.1]
  · by_cases h0 : S p q = 0
    · exact .inl h0
    · have := hT p q
      rw [if_neg (ne p q h0)] at this
      rcases this with h | h
      · exact .inr ⟨h.2.2, by simp [refG, h.1, h.2.1]⟩
      · exact absurd h.1 h0
  · have h3 := (hL p q).2.2.2 e he h1 h2
    have h3' : (slot 4 c.t e : ℝ) = 1 - S p q := by exact_mod_cast h3
    simp only [qv, Cert.tq, Nat.sub_eq]
    have := cast_tsub (slot 4 c.t e) 1
    rw [this, h3']; push_cast; ring

end LinesR4.LocalK
