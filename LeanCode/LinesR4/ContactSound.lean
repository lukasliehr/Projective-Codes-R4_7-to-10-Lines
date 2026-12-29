import LinesR4.ContactArith
import LinesR4.ContactForm

/-!
# Soundness of the checker of the contact test

If the checker accepts a certificate, then the quadratic form of `LinesR4.ContactForm` is positive definite, and the assumptions on its matrices hold.
-/

namespace LinesR4.LocalK
open CAP CAP.NumberField CAP.PSD Finset Matrix

theorem allN_sound {f : ℕ → Bool} : ∀ {n : ℕ}, allN n f = true → ∀ i < n, f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' : (f n && allN n f) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact allN_sound h'.2 i hi
    · exact h'.1

theorem eqQ_sound {d : ℕ} {x y : Quad} (h : eqQ x y = true) : qv d x = qv d y := by
  simp only [eqQ, Bool.and_eq_true] at h
  have h1 : x.1 + y.2.1 = y.1 + x.2.1 := Nat.eq_of_beq_eq_true h.1
  have h2 : x.2.2.1 + y.2.2.2 = y.2.2.1 + x.2.2.2 := Nat.eq_of_beq_eq_true h.2
  have h1' : (x.1 : ℝ) + y.2.1 = y.1 + x.2.1 := by exact_mod_cast h1
  have h2' : (x.2.2.1 : ℝ) + y.2.2.2 = y.2.2.1 + x.2.2.2 := by exact_mod_cast h2
  unfold qv; linear_combination h1' + Real.sqrt d * h2'

theorem sx_eq (n i j : ℕ) : sx n i j = n * min i j + max i j := by
  unfold sx
  cases h : Nat.ble i j with
  | true => have := Nat.le_of_ble_eq_true h; rw [min_eq_left this, max_eq_right this]; rfl
  | false =>
    have : ¬ i ≤ j := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
    rw [min_eq_right (by omega), max_eq_left (by omega)]; rfl

theorem sx_comm (n i j : ℕ) : sx n i j = sx n j i := by rw [sx_eq, sx_eq, min_comm, max_comm]

theorem sx_minmax (n i j : ℕ) : sx n (min i j) (max i j) = sx n i j := by
  rw [sx_eq, sx_eq]; congr 1
  · rcases le_total i j with h | h <;> simp [h]
  · rcases le_total i j with h | h <;> simp [h]

theorem tab2_frc (n m : ℕ) (f : ℕ → ℕ → Quad) (k : List (List Quad) → Bool) :
    tab2 n m (fun i j F => frcQ (f i j) F) k = k ((List.range n).map fun i => (List.range m).map (f i)) := tab2_eq (fun _ _ _ _ _ => rfl) k

theorem tab3_frc (n m l : ℕ) (f : ℕ → ℕ → ℕ → Quad) (k : List (List (List Quad)) → Bool) :
    tab3 n m l (fun i j a F => frcQ (f i j a) F) k = k ((List.range n).map fun i => (List.range m).map fun j => (List.range l).map (f i j)) := tab3_eq (fun _ _ _ _ _ _ _ => rfl) k

/-- the entry of the table of `bhb` -/
def bhV (d k : ℕ) (B H : ℕ → ℕ → Quad) (p q : ℕ) : Quad :=
  dotV d ((List.range k).map fun i => dotV d ((List.range k).map (B p)) ((List.range k).map (H i)) zQ) ((List.range k).map (B q)) zQ

theorem bhb_eq (d n k : ℕ) (B H : ℕ → ℕ → Quad) (K : List (List Quad) → Bool) :
    bhb d n k ((List.range n).map fun p => (List.range k).map (B p)) ((List.range k).map fun p => (List.range k).map (H p)) K
      = K ((List.range n).map fun p => (List.range n).map (bhV d k B H p)) := by
  unfold bhb
  rw [tab2_eq (f := fun p i => dotV d ((List.range k).map (B p)) ((List.range k).map (H i)) zQ) fun p hp i hi F => by
    rw [dotC_eq, nth_map _ _ hp, nth_map _ _ hi]]
  exact tab2_eq (fun p hp q hq F => by rw [dotC_eq, nth_map _ _ hp, nth_map _ _ hq]; rfl) K

theorem qv_bhV (d n k : ℕ) (B H : ℕ → ℕ → Quad) (p q : Fin n) :
    qv d (bhV d k B H p q) = ((Matrix.of fun (p : Fin n) (i : Fin k) => qv d (B p i)) * (Matrix.of fun i j : Fin k => qv d (H i j))ᵀ * (Matrix.of fun (p : Fin n) (i : Fin k) => qv d (B p i))ᵀ) p q := by
  rw [bhV, qv_dot]
  simp only [qv_dot, mul_apply, transpose_apply, of_apply]

variable (c : Cert)

/-- the real matrices of the data -/
noncomputable def Cert.rM : Matrix (Fin c.n) (Fin c.n) ℝ := of fun i j => qv c.d (c.Mq i j)
noncomputable def Cert.rL : Matrix (Fin c.k) (Fin c.k) ℝ := of fun i j => qv c.d (c.Lq i j)
noncomputable def Cert.rB : Matrix (Fin c.n) (Fin c.k) ℝ := of fun p i => qv c.d (c.Bq p i)
noncomputable def Cert.rD : Matrix (Fin c.m) (Fin c.m) ℝ := of fun i j => qv c.d (c.Dq i j)
noncomputable def Cert.rX : Matrix (Fin c.n) (Fin 4) ℝ := of fun p j => qv c.d (c.Xq p j)
noncomputable def Cert.rE (j : ℕ) : ℝ := qv c.d (sq c.w c.E j)

theorem Mq_comm (i j : ℕ) : c.Mq i j = c.Mq j i := by unfold Cert.Mq; rw [sx_comm]
theorem Lq_comm (i j : ℕ) : c.Lq i j = c.Lq j i := by unfold Cert.Lq; rw [sx_comm]
theorem Dq_comm (i j : ℕ) : c.Dq i j = c.Dq j i := by unfold Cert.Dq; rw [sx_comm]
theorem Cq_comm (i j : ℕ) : c.Cq i j = c.Cq j i := by unfold Cert.Cq; rw [sx_comm]
theorem Mq_minmax (i j : ℕ) : c.Mq (min i j) (max i j) = c.Mq i j := by unfold Cert.Mq; rw [sx_minmax]
theorem Dq_minmax (i j : ℕ) : c.Dq (min i j) (max i j) = c.Dq i j := by unfold Cert.Dq; rw [sx_minmax]

/-! ## The reference -/

structure RefOk : Prop where
  gram : ∀ p q : Fin c.n, ∑ j : Fin 4, c.rX p j * c.rE j * c.rX q j = c.u * qv c.d (sq c.w c.G (c.n * p + q))
  ker : ∀ (i : Fin c.k) (j : Fin 4), ∑ p, c.rB p i * c.rX p j = 0
  pos : ∀ j : Fin 4, 0 < c.rE j
  inv : ∀ j : Fin 4, c.rE j * qv c.d (sq c.w c.J j) = c.γ * (c.u * c.v)
  frame : (of fun i j : Fin 4 => c.γ * (c.rXᵀ * c.rM * c.rX) i j - if i = j then c.S * qv c.d (sq c.w c.J i) else 0).PosDef

theorem refOk_sound (h : c.refOk = true) : RefOk c := by
  unfold Cert.refOk at h
  rw [tab2_frc, tab2_frc, tab2_frc, tab2_frc, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [tab2_frc, tab2_eq (f := fun j p => dotV c.d ((List.range c.n).map (c.Mq p)) ((List.range c.n).map fun q => c.Xq q j) zQ) fun j hj p hp F => by
      rw [dotC_eq, nth_map _ _ hp, nth_map _ _ hj],
    tab2_eq (f := fun i j => dotV c.d ((List.range c.n).map fun q => c.Xq q i) ((List.range c.n).map fun p => dotV c.d ((List.range c.n).map (c.Mq p)) ((List.range c.n).map fun q => c.Xq q j) zQ) zQ)
      fun i hi j hj F => by rw [dotC_eq, nth_map _ _ hi, nth_map _ _ hj]] at h4
  refine ⟨fun p q => ?_, fun i j => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · have := allN_sound (allN_sound h1 p p.isLt) q q.isLt
    rw [dotC_eq, nth_map _ _ p.isLt, nth_map _ _ q.isLt] at this
    have := eqQ_sound (d := c.d) this
    rw [qv_dot, qv_mul, qv_nat] at this
    simp only [qv_mul] at this
    exact this
  · have := allN_sound (allN_sound h2 i i.isLt) j j.isLt
    rw [dotC_eq, nth_map _ _ i.isLt, nth_map _ _ j.isLt] at this
    have := eqQ_sound (d := c.d) this
    rwa [qv_dot, qv_zQ] at this
  · have := allN_sound h3 j j.isLt
    rw [Bool.and_eq_true] at this
    exact pos_of_posQ _ _ this.1
  · have := allN_sound h3 j j.isLt
    rw [Bool.and_eq_true] at this
    have := eqQ_sound (d := c.d) this.2
    rw [qv_mul, qv_nat] at this
    rw [Cert.rE, this]; simp only [Nat.mul_eq]; push_cast; ring
  · have h5 := (pd_sound h4).posDef
    have hs : ∀ i j : Fin 4, (c.rXᵀ * c.rM * c.rX) i j = (c.rXᵀ * c.rM * c.rX) j i := by
      have hM : c.rMᵀ = c.rM := by ext i j; simp only [Cert.rM, transpose_apply, of_apply, Mq_comm c j i]
      have : (c.rXᵀ * c.rM * c.rX)ᵀ = c.rXᵀ * c.rM * c.rX := by rw [transpose_mul, transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]
      intro i j; conv_lhs => rw [← this]
      rfl
    have val : ∀ i j : Fin 4, qv c.d (dotV c.d ((List.range c.n).map fun q => c.Xq q i) ((List.range c.n).map fun p => dotV c.d ((List.range c.n).map (c.Mq p)) ((List.range c.n).map fun q => c.Xq q j) zQ) zQ)
        = (c.rXᵀ * c.rM * c.rX) i j := by
      intro i j
      rw [Matrix.mul_assoc, qv_dot]
      simp only [qv_dot, mul_apply, transpose_apply]
      rfl
    convert h5 using 1
    ext i j
    simp only [of_apply, qv_sub, qv_mul, qv_nat]
    have beq : ∀ a b : ℕ, qv c.d (Bool.rec zQ (mulQ c.d (c.S, 0, 0, 0) (sq c.w c.J a)) (Nat.beq a b)) = if a = b then c.S * qv c.d (sq c.w c.J a) else 0 := by
      intro a b
      by_cases hab : a = b
      · rw [if_pos hab, show Nat.beq a b = true by subst hab; clear hs val h5 h4 h3 h2 h1; induction a with | zero => rfl | succ a ih => exact ih]
        change qv c.d (mulQ c.d (c.S, 0, 0, 0) (sq c.w c.J a)) = _
        rw [qv_mul, qv_nat]
      · rw [if_neg hab, show Nat.beq a b = false by by_contra h; exact hab (Nat.eq_of_beq_eq_true (by simpa using h))]
        exact qv_zQ _
    rw [beq]
    rcases le_total (i : ℕ) j with hij | hij
    · rw [min_eq_left hij, max_eq_right hij, nth_map _ _ i.isLt, nth_map _ _ j.isLt, val]
      simp only [Fin.ext_iff]
    · rw [min_eq_right hij, max_eq_left hij, nth_map _ _ j.isLt, nth_map _ _ i.isLt, val, hs i j]
      by_cases e : i = j
      · subst e; simp
      · rw [if_neg e, if_neg fun h => e (Fin.ext h.symm)]

/-! ## The matrices `L - A` -/

/-- the table `W` is that of `B H Bᵀ` for a matrix `H ≤ L` -/
def Good (W : List (List Quad)) (H : Matrix (Fin c.k) (Fin c.k) ℝ) : Prop :=
  Hᵀ = H ∧ (c.rL - H).PosSemidef ∧ ∀ r s : Fin c.n, qv c.d (nth zQ (nth [] W r) s) = (c.rB * H * c.rBᵀ) r s

theorem types_sound {K : List (List (List Quad)) → Bool} : ∀ (As : List (Nat × Wit)) (Ws : List (List (List Quad))) (l : ℕ),
    (∀ u < l, ∃ H, Good c (nth [] Ws u) H) → c.types ((List.range c.n).map fun p => (List.range c.k).map (c.Bq p)) K As Ws = true →
    ∃ Ws', K Ws' = true ∧ ∀ u < l + lenT As, ∃ H, Good c (nth [] Ws' u) H
  | [], Ws, l, h, H => ⟨Ws, H, h⟩
  | a :: As, Ws, l, h, H => by
    change (pd c.d c.k a.2 (fun i j => sg c.w a.1 (sx c.k i j)) && tab2 c.k c.k (fun i j F => frcQ (c.Hq a.1 i j) F) fun Ht =>
      bhb c.d c.n c.k ((List.range c.n).map fun p => (List.range c.k).map (c.Bq p)) Ht fun W => c.types ((List.range c.n).map fun p => (List.range c.k).map (c.Bq p)) K As (W :: Ws)) = true at H
    rw [Bool.and_eq_true, tab2_frc, bhb_eq] at H
    have h' : ∀ u < l + 1, ∃ H, Good c (nth [] (((List.range c.n).map fun p => (List.range c.n).map (bhV c.d c.k c.Bq (c.Hq a.1) p)) :: Ws) u) H := by
      intro u hu
      cases u with
      | succ u => exact h u (by omega)
      | zero =>
        have hA := (pd_sound H.1).posDef.posSemidef
        have hsym : ∀ i j : Fin c.k, c.Hq a.1 i j = c.Hq a.1 j i := fun i j => by unfold Cert.Hq; rw [Lq_comm, sx_comm]
        have hT : (of fun i j : Fin c.k => qv c.d (c.Hq a.1 i j))ᵀ = of fun i j : Fin c.k => qv c.d (c.Hq a.1 i j) := by
          ext i j; simp only [transpose_apply, of_apply, hsym j i]
        refine ⟨of fun i j => qv c.d (c.Hq a.1 i j), hT, ?_, fun r s => ?_⟩
        · convert hA using 1
          ext i j; simp only [Matrix.sub_apply, of_apply, Cert.rL, Cert.Hq, qv_sub, sx_minmax]; ring
        · change qv c.d (nth zQ (nth [] ((List.range c.n).map fun p => (List.range c.n).map (bhV c.d c.k c.Bq (c.Hq a.1) p)) r) s) = _
          rw [nth_map _ _ r.isLt, nth_map _ _ s.isLt, qv_bhV, hT]; rfl
    obtain ⟨Ws', h1, h2⟩ := types_sound As _ (l + 1) h' H.2
    exact ⟨Ws', h1, fun u hu => h2 u (by change u < l + (lenT As + 1) at hu; omega)⟩

/-! ## The entries of the final matrix -/

/-- the value that `Cert.ent` hands over -/
noncomputable def Cert.entV (Ws : List (List (List Quad))) (La Va : List (List (List Quad))) (e f p q r s : Nat) : Quad :=
  subQ (subQ
      (mulQ c.d (Nat.mul c.S (Nat.mul (Nat.mul c.z c.z) c.τd), 0, 0, 0)
        (addQ (mulQ c.d (c.tq e) (nth zQ (nth [] (nth [] Ws (slot 8 c.ty e)) r) s)) (mulQ c.d (c.tq f) (nth zQ (nth [] (nth [] Ws (slot 8 c.ty f)) p) q))))
      (mulQ c.d (Nat.mul c.τn (Nat.mul (Nat.mul c.z c.z) (Nat.mul c.z c.z)), 0, 0, 0) (addQ (mulQ c.d (c.Mq p r) (c.Mq q s)) (mulQ c.d (c.Mq p s) (c.Mq q r)))))
      (mulQ c.d (Nat.mul c.S c.τd, 0, 0, 0)
        (addQ (mulQ c.d (Nat.mul (Nat.mul c.z c.z) (Nat.mul c.z c.z), 0, 0, 0) (mulQ c.d (mulQ c.d (c.tq e) (c.tq f)) (c.Cq e f)))
          (addQ (dotV c.d (nth [] (nth [] La p) r) (nth [] (nth [] Va q) s) zQ) (dotV c.d (nth [] (nth [] La p) s) (nth [] (nth [] Va q) r) zQ))))

theorem ent_eq (Ws La Va : List (List (List Quad))) (e f p q r s : Nat) (F : Quad → Bool) : c.ent Ws La Va e f p q r s F = F (c.entV Ws La Va e f p q r s) := by
  unfold Cert.ent; rw [dotC_eq, dotC_eq]; rfl

/-- the sum of the compound term over the data -/
noncomputable def Cert.cmp (p r q s : ℕ) : ℝ := ∑ a : Fin c.m, ∑ b : Fin c.m, qv c.d (c.Dq a b) * (qv c.d (c.lam p r a) * qv c.d (c.lam q s b))

/-- what the test of the final matrix says -/
theorem final_sound (hfs : ∀ e < c.h, slot 4 c.fs e < c.n) (hsn : ∀ e < c.h, slot 4 c.sn e < c.n) {Ws : List (List (List Quad))} (H : c.final Ws = true) :
    ∃ g : ℕ → ℕ → ℝ, QPos c.h g ∧ ∀ e < c.h, ∀ f < c.h, e ≤ f → ∀ p q r s, p = slot 4 c.fs e → q = slot 4 c.sn e → r = slot 4 c.fs f → s = slot 4 c.sn f →
      g e f = c.S * (c.z * c.z * c.τd) * (qv c.d (c.tq e) * qv c.d (nth zQ (nth [] (nth [] Ws (slot 8 c.ty e)) r) s) + qv c.d (c.tq f) * qv c.d (nth zQ (nth [] (nth [] Ws (slot 8 c.ty f)) p) q))
        - c.τn * (c.z * c.z * (c.z * c.z)) * (qv c.d (c.Mq p r) * qv c.d (c.Mq q s) + qv c.d (c.Mq p s) * qv c.d (c.Mq q r))
        - c.S * c.τd * (c.z * c.z * (c.z * c.z) * (qv c.d (c.tq e) * qv c.d (c.tq f) * qv c.d (c.Cq e f)) + (c.cmp p r q s + c.cmp p s q r)) := by
  unfold Cert.final at H
  rw [tab3_frc, tab2_frc, tab3_eq (f := fun q s a => dotV c.d ((List.range c.m).map (c.Dq a)) ((List.range c.m).map (c.lam q s)) zQ) fun q hq s hs a ha F => by
    rw [dotC_eq, nth_map _ _ ha, nth_map _ _ hq, nth_map _ _ hs]] at H
  set La := (List.range c.n).map fun i => (List.range c.n).map fun j => (List.range c.m).map (c.lam i j) with hLa
  set Va := (List.range c.n).map fun q => (List.range c.n).map fun s => (List.range c.m).map fun a => dotV c.d ((List.range c.m).map (c.Dq a)) ((List.range c.m).map (c.lam q s)) zQ with hVa
  rw [tab2_eq (f := fun e f => Bool.rec zQ (c.entV Ws La Va e f (slot 4 c.fs e) (slot 4 c.sn e) (slot 4 c.fs f) (slot 4 c.sn f)) (Nat.ble e f)) fun e _ f _ F => by
    cases Nat.ble e f with
    | false => rfl
    | true => exact ent_eq c _ _ _ _ _ _ _ _ _ F] at H
  refine ⟨_, pd_sound H, ?_⟩
  have hdot : ∀ p < c.n, ∀ r < c.n, ∀ q < c.n, ∀ s < c.n, qv c.d (dotV c.d (nth [] (nth [] La p) r) (nth [] (nth [] Va q) s) zQ) = c.cmp p r q s := by
    intro p hp r hr q hq s hs
    rw [hLa, hVa, nth_map _ _ hp, nth_map _ _ hr, nth_map _ _ hq, nth_map _ _ hs, qv_dot]
    simp only [qv_dot, Cert.cmp, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  intro e he f hf hef p q r s rfl rfl rfl rfl
  rw [nth_map _ _ he, nth_map _ _ hf, Nat.ble_eq_true_of_le hef]
  change qv c.d (c.entV Ws La Va e f _ _ _ _) = _
  unfold Cert.entV
  simp only [qv_sub, qv_add, qv_mul, qv_nat, hdot _ (hfs e he) _ (hfs f hf) _ (hsn e he) _ (hsn f hf), hdot _ (hfs e he) _ (hsn f hf) _ (hsn e he) _ (hfs f hf), Nat.mul_eq]
  push_cast; ring

end LinesR4.LocalK
