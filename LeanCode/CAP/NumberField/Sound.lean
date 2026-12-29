module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import CAP.Core.PackedLemmas
public import CAP.NumberField.Kernel

/-!
# E4, number fields: soundness of the checker for `ℤ[√d]`

**Theorem** (`CAP.NumberField.check_sound`). Let `sem d prog []` be the list of the real numbers
that the program defines: `den` assigns to an instruction an integer, the number `√d`, or the sum,
the difference or the product of two earlier numbers. If
`CAP.NumberField.check d W prog claims = true`, then for every claim `(i, kind)` the number `x` of
register `i` satisfies `x = 0` (`kind = 0`), `0 < x` (`kind = 1`) or `x < 0` (`kind ≥ 2`).

The proof follows the checker: a quadruple `(ap, an, bp, bn)` has the value
`(ap - an) + (bp - bn) * √d` (`qv`), the operations on quadruples are the operations on their
values, and the comparison `posQ` decides the sign of a reduced quadruple.
-/

@[expose] public section

namespace CAP.NumberField

/-! ## Quadruples -/

/-- The real number of a quadruple. -/
noncomputable def qv (d : ℕ) (x : Quad) : ℝ :=
  ((x.1 : ℝ) - x.2.1) + ((x.2.2.1 : ℝ) - x.2.2.2) * Real.sqrt d

theorem cast_tsub (a b : ℕ) : ((a - b : ℕ) : ℝ) - ((b - a : ℕ) : ℝ) = (a : ℝ) - b := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_zero]
  · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_sub, neg_sub]

theorem qv_red (d : ℕ) (x : Quad) : qv d (red x) = qv d x := by
  show (((x.1 - x.2.1 : ℕ) : ℝ) - ((x.2.1 - x.1 : ℕ) : ℝ))
      + (((x.2.2.1 - x.2.2.2 : ℕ) : ℝ) - ((x.2.2.2 - x.2.2.1 : ℕ) : ℝ)) * Real.sqrt d = _
  rw [cast_tsub, cast_tsub]
  rfl

theorem qv_add (d : ℕ) (x y : Quad) : qv d (addQ x y) = qv d x + qv d y := by
  show qv d (red (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)) = _
  rw [qv_red]
  unfold qv
  push_cast
  ring

theorem qv_sub (d : ℕ) (x y : Quad) : qv d (subQ x y) = qv d x - qv d y := by
  show qv d (red (x.1 + y.2.1, x.2.1 + y.1, x.2.2.1 + y.2.2.2, x.2.2.2 + y.2.2.1)) = _
  rw [qv_red]
  unfold qv
  push_cast
  ring

theorem qv_mul (d : ℕ) (x y : Quad) : qv d (mulQ d x y) = qv d x * qv d y := by
  have hs : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  show qv d (red (x.1 * y.1 + x.2.1 * y.2.1 + d * (x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2),
    x.1 * y.2.1 + x.2.1 * y.1 + d * (x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1),
    x.1 * y.2.2.1 + x.2.1 * y.2.2.2 + (x.2.2.1 * y.1 + x.2.2.2 * y.2.1),
    x.1 * y.2.2.2 + x.2.1 * y.2.2.1 + (x.2.2.1 * y.2.1 + x.2.2.2 * y.1))) = _
  rw [qv_red]
  unfold qv
  push_cast
  linear_combination (((x.2.2.1 : ℝ) - x.2.2.2) * ((y.2.2.1 : ℝ) - y.2.2.2)) * hs.symm

/-- The comparison decides the sign of a reduced quadruple. -/
theorem pos_of_posQ (d : ℕ) (x : Quad) (h : posQ d (red x) = true) : 0 < qv d x := by
  rw [← qv_red]
  have h' : (x.2.1 - x.1) * (x.2.1 - x.1) + d * ((x.2.2.2 - x.2.2.1) * (x.2.2.2 - x.2.2.1))
      < (x.1 - x.2.1) * (x.1 - x.2.1) + d * ((x.2.2.1 - x.2.2.2) * (x.2.2.1 - x.2.2.2)) := by
    have h0 : Nat.blt _ _ = true := h
    rwa [Nat.blt_eq] at h0
  show 0 < (((x.1 - x.2.1 : ℕ) : ℝ) - ((x.2.1 - x.1 : ℕ) : ℝ))
      + (((x.2.2.1 - x.2.2.2 : ℕ) : ℝ) - ((x.2.2.2 - x.2.2.1 : ℕ) : ℝ)) * Real.sqrt d
  have hpn : x.1 - x.2.1 = 0 ∨ x.2.1 - x.1 = 0 := by omega
  have hqm : x.2.2.1 - x.2.2.2 = 0 ∨ x.2.2.2 - x.2.2.1 = 0 := by omega
  generalize x.1 - x.2.1 = p at *
  generalize x.2.1 - x.1 = n at *
  generalize x.2.2.1 - x.2.2.2 = q at *
  generalize x.2.2.2 - x.2.2.1 = m at *
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hs : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  have hR : (n : ℝ) * n + d * ((m : ℝ) * m) < (p : ℝ) * p + d * ((q : ℝ) * q) := by exact_mod_cast h'
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases hpn with rfl | rfl <;> rcases hqm with rfl | rfl <;> simp only [Nat.cast_zero] at hR ⊢
  · -- `p = 0`, `q = 0`: impossible
    nlinarith [mul_nonneg hn0 hn0, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (mul_nonneg hm0 hm0)]
  · -- `p = 0`, `m = 0`: `n < q * √d`
    by_contra hcon
    have h1 : (q : ℝ) * Real.sqrt d ≤ n := by linarith
    have h2 : (q : ℝ) * Real.sqrt d * (q * Real.sqrt d) ≤ n * n :=
      mul_self_le_mul_self (mul_nonneg hq0 hs0) h1
    nlinarith [h2, hs]
  · -- `n = 0`, `q = 0`: `m * √d < p`
    by_contra hcon
    have h1 : (p : ℝ) ≤ m * Real.sqrt d := by linarith
    have h2 : (p : ℝ) * p ≤ m * Real.sqrt d * (m * Real.sqrt d) := mul_self_le_mul_self hp0 h1
    nlinarith [h2, hs]
  · -- `n = 0`, `m = 0`: `p + q * √d > 0`
    by_contra hcon
    have h1 : (p : ℝ) + q * Real.sqrt d ≤ 0 := by linarith
    have h2 : (q : ℝ) * Real.sqrt d = 0 := by nlinarith [mul_nonneg hq0 hs0]
    have h3 : (p : ℝ) = 0 := by nlinarith [mul_nonneg hq0 hs0]
    have h4 : (d : ℝ) * ((q : ℝ) * q) = (q * Real.sqrt d) * (q * Real.sqrt d) := by
      rw [show (q : ℝ) * Real.sqrt d * (q * Real.sqrt d) = (q : ℝ) * q * (Real.sqrt d * Real.sqrt d) by ring, hs]
      ring
    rw [h3, h4, h2] at hR
    simp at hR

/-! ## The real numbers of a program -/

/-- The real number that an instruction defines from the registers `regs`. -/
noncomputable def den (d : ℕ) (regs : List ℝ) : Instr → ℝ
  | .int n => n
  | .rt => Real.sqrt d
  | .add i j => regs.getD i 0 + regs.getD j 0
  | .sub i j => regs.getD i 0 - regs.getD j 0
  | .mul i j => regs.getD i 0 * regs.getD j 0

/-- The registers after a program that starts with the registers `regs`. -/
noncomputable def sem (d : ℕ) : List Instr → List ℝ → List ℝ
  | [], regs => regs
  | ins :: rest, regs => sem d rest (regs ++ [den d regs ins])

/-- What a claim of the kind `kind` states about a real number. -/
def kindHolds : ℕ → ℝ → Prop
  | 0, x => x = 0
  | 1, x => 0 < x
  | _, x => x < 0

/-! ## Registers of four slots -/

/-- The four numbers of a quadruple. -/
def qf4 (x : Quad) : ℕ → ℕ
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2.1
  | _ => x.2.2.2

theorem packQ_packSum (W : ℕ) (x : Quad) : packQ W x = packSum W 4 (qf4 x) := by
  have e : packQ W x = x.1 + (x.2.1 + (x.2.2.1 + x.2.2.2 * 2 ^ W) * 2 ^ W) * 2 ^ W := by
    simp only [← Nat.shiftLeft_eq]
    rfl
  rw [e]
  simp only [packSum, Finset.sum_range_succ, Finset.sum_range_zero, qf4]
  ring

theorem fits_of_lor {W : ℕ} {x : Quad} (h : ((x.1 ||| x.2.1) ||| (x.2.2.1 ||| x.2.2.2)) >>> W = 0) :
    ∀ j, j < 4 → qf4 x j < 2 ^ W := by
  obtain ⟨h1, h2⟩ := lt_of_lor_lt (lt_of_shiftRight_eq_zero h)
  obtain ⟨h3, h4⟩ := lt_of_lor_lt h1
  obtain ⟨h5, h6⟩ := lt_of_lor_lt h2
  intro j hj
  interval_cases j
  · exact h3
  · exact h4
  · exact h5
  · exact h6

theorem rdQ_push_lo (W R k v i : ℕ) (hR : R < 2 ^ (W * (4 * k))) (hi : i < k) :
    rdQ W (R + v * 2 ^ (W * (4 * k))) i = rdQ W R i := by
  show (slot W _ (4 * i), slot W _ (4 * i + 1), slot W _ (4 * i + 2), slot W _ (4 * i + 3))
    = (slot W R (4 * i), slot W R (4 * i + 1), slot W R (4 * i + 2), slot W R (4 * i + 3))
  rw [slot_add_mul_lo W (4 * k) R v (4 * i) hR (by omega),
    slot_add_mul_lo W (4 * k) R v (4 * i + 1) hR (by omega),
    slot_add_mul_lo W (4 * k) R v (4 * i + 2) hR (by omega),
    slot_add_mul_lo W (4 * k) R v (4 * i + 3) hR (by omega)]

theorem rdQ_push_hi (W R k : ℕ) (x : Quad) (hR : R < 2 ^ (W * (4 * k))) (hx : ∀ j, j < 4 → qf4 x j < 2 ^ W) :
    rdQ W (R + packQ W x * 2 ^ (W * (4 * k))) k = x := by
  show (slot W _ (4 * k + 0), slot W _ (4 * k + 1), slot W _ (4 * k + 2), slot W _ (4 * k + 3)) = _
  rw [slot_add_mul_hi W (4 * k) R _ 0 hR, slot_add_mul_hi W (4 * k) R _ 1 hR,
    slot_add_mul_hi W (4 * k) R _ 2 hR, slot_add_mul_hi W (4 * k) R _ 3 hR, packQ_packSum,
    slot_packSum W 4 _ hx 0 (by omega), slot_packSum W 4 _ hx 1 (by omega),
    slot_packSum W 4 _ hx 2 (by omega), slot_packSum W 4 _ hx 3 (by omega)]
  rfl

/-! ## The loop -/

/-- The packed number `R` consists of `k` registers whose values are the numbers of `regs`. -/
def Inv (d W R k : ℕ) (regs : List ℝ) : Prop :=
  regs.length = k ∧ R < 2 ^ (W * (4 * k)) ∧ ∀ i, i < k → qv d (rdQ W R i) = regs.getD i 0

theorem step_sound (d W R k : ℕ) (regs : List ℝ) (hI : Inv d W R k regs) (ins : Instr)
    (hok : (step d W R k ins).2 = true) : qv d (step d W R k ins).1 = den d regs ins := by
  obtain ⟨_, _, hE⟩ := hI
  cases ins with
  | int n =>
    show qv d (n, 0, 0, 0) = (n : ℝ)
    simp [qv]
  | rt =>
    show qv d (0, 0, 1, 0) = Real.sqrt d
    simp [qv]
  | add i j =>
    have h : (Nat.blt i k && Nat.blt j k) = true := hok
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
    show qv d (addQ (rdQ W R i) (rdQ W R j)) = regs.getD i 0 + regs.getD j 0
    rw [qv_add, hE i h.1, hE j h.2]
  | sub i j =>
    have h : (Nat.blt i k && Nat.blt j k) = true := hok
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
    show qv d (subQ (rdQ W R i) (rdQ W R j)) = regs.getD i 0 - regs.getD j 0
    rw [qv_sub, hE i h.1, hE j h.2]
  | mul i j =>
    have h : (Nat.blt i k && Nat.blt j k) = true := hok
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
    show qv d (mulQ d (rdQ W R i) (rdQ W R j)) = regs.getD i 0 * regs.getD j 0
    rw [qv_mul, hE i h.1, hE j h.2]

theorem getD_append_lt (l l' : List ℝ) (i : ℕ) (h : i < l.length) : (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_length (l : List ℝ) (v : ℝ) : (l ++ [v]).getD l.length 0 = v := by
  simp [List.getD_eq_getElem?_getD]

theorem bool_rec_and (c t : Bool) : Bool.rec (motive := fun _ => Bool) false t c = (c && t) := by
  cases c <;> rfl

theorem run_sound (d W : ℕ) (fin : ℕ → ℕ → Bool) : ∀ (prog : List Instr) (R k : ℕ) (regs : List ℝ),
    Inv d W R k regs → run d W fin prog R k = true →
    ∃ R' k', Inv d W R' k' (sem d prog regs) ∧ fin R' k' = true
  | [], R, k, _, hI, h => ⟨R, k, hI, h⟩
  | ins :: rest, R, k, regs, hI, h => by
    have h' : Bool.rec (motive := fun _ => Bool) false
        (run d W fin rest (R + packQ W (step d W R k ins).1 <<< (4 * W * k)) (k + 1))
        ((step d W R k ins).2 &&
          Nat.beq ((((step d W R k ins).1.1 ||| (step d W R k ins).1.2.1)
            ||| ((step d W R k ins).1.2.2.1 ||| (step d W R k ins).1.2.2.2)) >>> W) 0) = true := h
    rw [bool_rec_and, Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨⟨hok, hfit⟩, hrest⟩ := h'
    have hv := step_sound d W R k regs hI ins hok
    have hx := fits_of_lor (Nat.eq_of_beq_eq_true hfit)
    obtain ⟨hlen, hR, hE⟩ := hI
    rw [Nat.shiftLeft_eq, show 4 * W * k = W * (4 * k) by ring] at hrest
    have hlast : (regs ++ [den d regs ins]).getD k 0 = den d regs ins := by
      rw [← hlen]
      exact getD_append_length _ _
    refine run_sound d W fin rest _ _ _ ⟨by simp [hlen], ?_, ?_⟩ hrest
    · have h1 := add_mul_lt_two_pow W (4 * k) 4 R (packQ W (step d W R k ins).1) hR
        (by rw [packQ_packSum]; exact packSum_lt W 4 _ hx)
      rwa [show 4 * k + 4 = 4 * (k + 1) by ring] at h1
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · rw [rdQ_push_lo W R k _ i hR hlt, getD_append_lt _ _ _ (by rw [hlen]; exact hlt)]
        exact hE i hlt
      · subst heq
        rw [rdQ_push_hi W R i _ hR hx, hlast]
        exact hv

/-! ## The claims and the theorem -/

theorem claimOk_sound (d : ℕ) (x : Quad) (kind : ℕ) (h : claimOk d x kind = true) :
    kindHolds kind (qv d x) := by
  cases kind with
  | zero =>
    have h' : (Nat.beq x.1 x.2.1 && Nat.beq x.2.2.1 x.2.2.2) = true := h
    rw [Bool.and_eq_true] at h'
    have e1 : x.1 = x.2.1 := Nat.eq_of_beq_eq_true h'.1
    have e2 : x.2.2.1 = x.2.2.2 := Nat.eq_of_beq_eq_true h'.2
    show qv d x = 0
    unfold qv
    rw [e1, e2]
    simp
  | succ k =>
    cases k with
    | zero => exact pos_of_posQ d x h
    | succ j =>
      have h' : posQ d (red (x.2.1, x.1, x.2.2.2, x.2.2.1)) = true := h
      have hp := pos_of_posQ d _ h'
      show qv d x < 0
      have e : qv d (x.2.1, x.1, x.2.2.2, x.2.2.1) = -qv d x := by
        unfold qv
        ring
      rw [e] at hp
      linarith

theorem claimsOk_sound (d W R k : ℕ) (regs : List ℝ) (hI : Inv d W R k regs) :
    ∀ claims : List (ℕ × ℕ), claimsOk d W R k claims = true →
      ∀ c ∈ claims, kindHolds c.2 (regs.getD c.1 0)
  | [], _, c, hc => by simp at hc
  | e :: rest, h, c, hc => by
    have h' : (Nat.blt e.1 k && claimOk d (rdQ W R e.1) e.2 && claimsOk d W R k rest) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at h'
    rcases List.mem_cons.mp hc with rfl | hmem
    · rw [← hI.2.2 c.1 h'.1.1]
      exact claimOk_sound d _ _ h'.1.2
    · exact claimsOk_sound d W R k regs hI rest h'.2 c hmem

/-- **Soundness of the checker of E4 for `ℤ[√d]`.** If the checker accepts, every claimed register
is zero, positive or negative, as claimed. -/
theorem check_sound (d W : ℕ) (prog : List Instr) (claims : List (ℕ × ℕ))
    (h : check d W prog claims = true) : ∀ c ∈ claims, kindHolds c.2 ((sem d prog []).getD c.1 0) := by
  have hI : Inv d W 0 0 [] := ⟨rfl, Nat.two_pow_pos _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨R', k', hI', hfin⟩ := run_sound d W _ prog 0 0 [] hI h
  exact claimsOk_sound d W R' k' _ hI' claims hfin

end CAP.NumberField
