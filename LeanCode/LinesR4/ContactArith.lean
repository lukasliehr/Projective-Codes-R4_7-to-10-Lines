import LinesR4.ContactChecker
import CAP.PSD.Sound
import CAP.NumberField.Sound
import CAP.Core.Triangular

/-!
# Soundness of the arithmetic of the contact test

What the checker of the contact test computes: tables, scalar products, and positive definite matrices over `ℤ[√d]`.
-/

namespace LinesR4.LocalK
open CAP CAP.NumberField CAP.PSD Finset

/-! ## Tables -/

theorem frcQ_eq (x : Quad) (F : Quad → Bool) : frcQ x F = F x := rfl

theorem mkC_eq {β : Type} {n : ℕ} {g : ℕ → (β → Bool) → Bool} {f : ℕ → β} (h : ∀ i < n, ∀ k, g i k = k (f i)) (k : List β → Bool) :
    mkC n g k = k ((List.range n).map f) := by
  have aux : ∀ m ≤ n, ∀ l, Nat.rec (motive := fun _ => List β → Bool) k (fun i ih l => g i fun x => ih (x :: l)) m l = k ((List.range m).map f ++ l) := by
    intro m
    induction m with
    | zero => intro _ l; rfl
    | succ m ih =>
      intro hm l
      show g m _ = _
      rw [h m (by omega)]
      refine (ih (by omega) _).trans ?_
      rw [List.range_succ, List.map_append, List.append_assoc]; rfl
  have := aux n le_rfl []
  rwa [List.append_nil] at this

theorem nth_getD {β : Type} (o : β) : ∀ (i : ℕ) (l : List β), nth o l i = l.getD i o
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, _ :: t => nth_getD o i t

theorem nth_map {β : Type} (o : β) {n i : ℕ} (f : ℕ → β) (h : i < n) : nth o ((List.range n).map f) i = f i := by
  rw [nth_getD]; simp [List.getD, h]

theorem tab2_eq {n m : ℕ} {g : ℕ → ℕ → (Quad → Bool) → Bool} {f : ℕ → ℕ → Quad} (h : ∀ i < n, ∀ j < m, ∀ k, g i j k = k (f i j)) (k : List (List Quad) → Bool) :
    tab2 n m g k = k ((List.range n).map fun i => (List.range m).map (f i)) :=
  mkC_eq (fun i hi k => mkC_eq (h i hi) k) k

theorem tab3_eq {n m l : ℕ} {g : ℕ → ℕ → ℕ → (Quad → Bool) → Bool} {f : ℕ → ℕ → ℕ → Quad} (h : ∀ i < n, ∀ j < m, ∀ a < l, ∀ k, g i j a k = k (f i j a)) (k : List (List (List Quad)) → Bool) :
    tab3 n m l g k = k ((List.range n).map fun i => (List.range m).map fun j => (List.range l).map (f i j)) :=
  mkC_eq (fun i hi k => tab2_eq (h i hi) k) k

/-! ## Scalar products -/

/-- the value that `dotC` hands over -/
def dotV (d : ℕ) : List Quad → List Quad → Quad → Quad
  | a :: l, b :: m, acc => dotV d l m (mac d acc a b)
  | [], _, acc => red acc
  | _ :: _, [], acc => red acc

theorem dotC_eq (d : ℕ) (F : Quad → Bool) : ∀ l m acc, dotC d F l m acc = F (dotV d l m acc)
  | a :: l, b :: m, acc => dotC_eq d F l m (mac d acc a b)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

theorem qv_mac (d : ℕ) (x a b : Quad) : qv d (mac d x a b) = qv d x + qv d a * qv d b := by
  have hd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt d.cast_nonneg
  simp only [qv, mac, Nat.add_eq, Nat.mul_eq]; push_cast
  linear_combination (-((a.2.2.1 : ℝ) - a.2.2.2) * (b.2.2.1 - b.2.2.2)) * hd

theorem qv_zQ (d : ℕ) : qv d zQ = 0 := by simp [qv, zQ]

theorem qv_nat (d n : ℕ) : qv d (n, 0, 0, 0) = n := by simp [qv]

theorem qv_dotV (d : ℕ) (f g : ℕ → Quad) : ∀ (l : List ℕ) (acc : Quad), qv d (dotV d (l.map f) (l.map g) acc) = qv d acc + (l.map fun i => qv d (f i) * qv d (g i)).sum
  | [], acc => by simp [dotV, qv_red]
  | a :: l, acc => by
    rw [List.map_cons, List.map_cons, dotV, qv_dotV d f g l, qv_mac, List.map_cons, List.sum_cons, add_assoc]

theorem qv_dot (d n : ℕ) (f g : ℕ → Quad) : qv d (dotV d ((List.range n).map f) ((List.range n).map g) zQ) = ∑ i : Fin n, qv d (f i) * qv d (g i) := by
  rw [qv_dotV, qv_zQ, zero_add, Finset.sum_range (fun i => qv d (f i) * qv d (g i)) |>.symm]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-! ## Positive definite matrices -/

/-- the matrix with the upper triangle `g` is positive definite -/
def QPos (n : ℕ) (g : ℕ → ℕ → ℝ) : Prop := ∀ x : Fin n → ℝ, x ≠ 0 → 0 < ∑ i : Fin n, ∑ j : Fin n, g (min i j) (max i j) * (x i * x j)

/-- the entry that `tri` stores -/
noncomputable def triV (h q p : ℕ) (f : ℕ → ℕ → Quad) (i s : ℕ) : ℕ := encA h q p (Nat.beq s 0) (f i (i + s)) - encB q p (Nat.beq s 0) (f i (i + s))

theorem tri_sound {w h q p n : ℕ} {f : ℕ → ℕ → Quad} {k : ℕ → Bool} (H : tri w h q p n f k = true) :
    ∃ R, k R = true ∧ ∀ i < n, ∀ s < n - i, encB q p (Nat.beq s 0) (f i (i + s)) ≤ encA h q p (Nat.beq s 0) (f i (i + s)) ∧ triEnt w n R i s = triV h q p f i s := by
  -- the inner loop
  have inner : ∀ (i : ℕ) (k' : ℕ → Bool) (c R : ℕ), Nat.rec (motive := fun _ => ℕ → Bool) k'
      (fun s ih' R' => frcQ (f i (Nat.add i s)) fun x => frcP (encA h q p (Nat.beq s 0) x) fun A => frcP (encB q p (Nat.beq s 0) x) fun B =>
        Bool.rec false (frcP (Nat.add (Nat.sub A B) (Nat.shiftLeft R' w)) ih') (Nat.ble B A && Nat.blt (Nat.sub A B) (Nat.shiftLeft 1 w))) c R = true →
      k' (packSum w c (triV h q p f i) + R * 2 ^ (w * c)) = true ∧ ∀ s < c, encB q p (Nat.beq s 0) (f i (i + s)) ≤ encA h q p (Nat.beq s 0) (f i (i + s)) ∧ triV h q p f i s < 2 ^ w := by
    intro i k' c
    induction c with
    | zero => intro R hR; exact ⟨by simpa using hR, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
    | succ c ih =>
      intro R hR
      change Bool.rec false _ (Nat.ble (encB q p (Nat.beq c 0) (f i (i + c))) (encA h q p (Nat.beq c 0) (f i (i + c))) && Nat.blt (triV h q p f i c) (Nat.shiftLeft 1 w)) = true at hR
      cases hb : (Nat.ble (encB q p (Nat.beq c 0) (f i (i + c))) (encA h q p (Nat.beq c 0) (f i (i + c))) && Nat.blt (triV h q p f i c) (Nat.shiftLeft 1 w)) with
      | false => rw [hb] at hR; exact absurd hR Bool.false_ne_true
      | true =>
        rw [hb] at hR
        rw [Bool.and_eq_true] at hb
        have h1 := Nat.le_of_ble_eq_true hb.1
        have h2 : triV h q p f i c < 2 ^ w := by
          have := Nat.le_of_ble_eq_true hb.2
          rwa [show Nat.shiftLeft 1 w = 2 ^ w from Nat.one_shiftLeft w] at this
        obtain ⟨h3, h4⟩ := ih (triV h q p f i c + R * 2 ^ w) (by rw [← Nat.shiftLeft_eq]; exact hR)
        refine ⟨?_, fun s hs => ?_⟩
        · rw [show packSum w (c + 1) (triV h q p f i) + R * 2 ^ (w * (c + 1)) = packSum w c (triV h q p f i) + (triV h q p f i c + R * 2 ^ w) * 2 ^ (w * c) by
            unfold packSum; rw [sum_range_succ, Nat.mul_succ, pow_add]; ring]
          exact h3
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
          · exact h4 s hs
          · exact ⟨h1, h2⟩
  have outer : ∀ (m : ℕ), m ≤ n → ∀ R, Nat.rec (motive := fun _ => ℕ → Bool) k
    (fun i ih R => Nat.rec (motive := fun _ => ℕ → Bool) ih
      (fun s ih' R' => frcQ (f i (Nat.add i s)) fun x => frcP (encA h q p (Nat.beq s 0) x) fun A => frcP (encB q p (Nat.beq s 0) x) fun B =>
        Bool.rec false (frcP (Nat.add (Nat.sub A B) (Nat.shiftLeft R' w)) ih') (Nat.ble B A && Nat.blt (Nat.sub A B) (Nat.shiftLeft 1 w))) (Nat.sub n i) R) m R = true →
      ∃ R', k R' = true ∧ R' / 2 ^ (w * triOff n m) = R ∧
        ∀ i < m, ∀ s < n - i, encB q p (Nat.beq s 0) (f i (i + s)) ≤ encA h q p (Nat.beq s 0) (f i (i + s)) ∧ triEnt w n R' i s = triV h q p f i s := by
    intro m
    induction m with
    | zero => intro _ R hR; exact ⟨R, hR, by simp [triOff_zero], fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ m ih =>
      intro hm R hR
      obtain ⟨h1, h2⟩ := inner m _ (n - m) R hR
      obtain ⟨R', h3, h4, h5⟩ := ih (by omega) _ h1
      have hlt : packSum w (n - m) (triV h q p f m) < 2 ^ (w * (n - m)) := packSum_lt w _ _ fun j hj => (h2 j hj).2
      refine ⟨R', h3, ?_, fun i hi s hs => ?_⟩
      · rw [triOff_succ, Nat.mul_add, pow_add, ← Nat.div_div_eq_div_mul, h4, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact h5 i hi s hs
        · refine ⟨(h2 s hs).1, ?_⟩
          rw [triEnt, ← slot_div, h4, slot_add_mul_lo _ _ _ _ _ hlt hs, slot_packSum _ _ _ (fun j hj => (h2 j hj).2) s hs]
  obtain ⟨R, h1, _, h3⟩ := outer n le_rfl 0 H
  exact ⟨R, h1, h3⟩

/-- the rational and the irrational part -/
def ra (x : Quad) : ℝ := (x.1 : ℝ) - x.2.1
def ir (x : Quad) : ℝ := (x.2.2.1 : ℝ) - x.2.2.2

theorem end_sound {P : Params} {n q p c : ℕ} {f : ℕ → ℕ → Quad} (hn : P.n = n)
    (H : tri P.w (Nat.shiftLeft 1 (Nat.sub P.a 1)) q p n f (fun R => check P R c) = true) : QPos n fun i j => q * ra (f i j) + p * ir (f i j) := by
  subst hn
  obtain ⟨R, h1, h2⟩ := tri_sound H
  have hP := check_sound P R c h1
  have hh : Nat.shiftLeft 1 (Nat.sub P.a 1) = 2 ^ (P.a - 1) := Nat.one_shiftLeft _
  rw [hh] at h2
  have key : ∀ i s, i < P.n → s < P.n - i → (dataEntry P R i (i + s) : ℝ) = (if s = 0 then 1 else 2) * (q * ra (f i (i + s)) + p * ir (f i (i + s))) := by
    intro i s hi hs
    obtain ⟨h3, h4⟩ := h2 i hi s hs
    unfold dataEntry
    rw [Nat.add_sub_cancel_left, h4, triV]
    push_cast [Nat.cast_sub h3]
    by_cases h0 : s = 0
    · subst h0
      simp only [encA, encB, Nat.beq, if_true, ra, ir, Nat.add_eq, Nat.mul_eq]; push_cast; ring
    · have : Nat.beq s 0 = false := by cases s with
        | zero => exact absurd rfl h0
        | succ s => rfl
      rw [this, if_neg h0]
      simp only [encA, encB, ra, ir, Nat.add_eq, Nat.mul_eq]; push_cast; ring
  intro x hx
  have h := hP.dotProduct_mulVec_pos hx
  have e : star x ⬝ᵥ ((gram P R).map (Int.cast : ℤ → ℝ)).mulVec x
      = 2 * ∑ i : Fin P.n, ∑ j : Fin P.n, (q * ra (f (min i j) (max i j)) + p * ir (f (min i j) (max i j))) * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, mul_sum, star_trivial, Pi.star_apply, Matrix.map_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold gram
    rcases lt_trichotomy i j with hij | hij | hij
    · have hij' : (i : ℕ) < j := hij
      have := key i (j - i) i.isLt (by omega)
      rw [Nat.add_sub_cancel' hij'.le, if_neg (by omega)] at this
      rw [if_neg hij.ne, if_pos hij, this, min_eq_left hij'.le, max_eq_right hij'.le]; ring
    · subst hij
      have := key i 0 i.isLt (by omega)
      rw [if_pos rfl, Nat.add_zero] at this
      rw [if_pos rfl]; push_cast; rw [this, min_self, max_self]; ring
    · have hij' : (j : ℕ) < i := hij
      have := key j (i - j) j.isLt (by omega)
      rw [Nat.add_sub_cancel' hij'.le, if_neg (by omega)] at this
      rw [if_neg hij.ne', if_neg hij.asymm, this, min_eq_right hij'.le, max_eq_left hij'.le]; ring
  rw [e] at h; linarith

/-- **Soundness of the test of positive definiteness over `ℤ[√d]`** -/
theorem pd_sound {d n : ℕ} {W : Wit} {f : ℕ → ℕ → Quad} (H : pd d n W f = true) : QPos n fun i j => qv d (f i j) := by
  simp only [pd, Bool.and_eq_true] at H
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  have g1 := end_sound (Nat.eq_of_beq_eq_true h1) h6
  have g2 := end_sound (Nat.eq_of_beq_eq_true h2) h7
  have hq : (0 : ℝ) < W.q := by exact_mod_cast Nat.le_of_ble_eq_true h3
  have hd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt d.cast_nonneg
  have hd0 := Real.sqrt_nonneg (d : ℝ)
  have k1 : (W.p1 : ℝ) ≤ Real.sqrt d * W.q := by
    have h : (W.p1 : ℝ) * W.p1 ≤ d * (W.q * W.q) := by exact_mod_cast Nat.le_of_ble_eq_true h4
    refine abs_le_of_sq_le_sq' (a := (W.p1 : ℝ)) ?_ (by positivity) |>.2
    nlinarith
  have k2 : Real.sqrt d * W.q ≤ W.p2 := by
    have h : (d : ℝ) * (W.q * W.q) ≤ W.p2 * W.p2 := by exact_mod_cast Nat.le_of_ble_eq_true h5
    refine abs_le_of_sq_le_sq' ?_ (Nat.cast_nonneg _) |>.2
    nlinarith
  intro x hx
  have a1 := g1 x hx
  have a2 := g2 x hx
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at a1 a2
  have e : ∑ i : Fin n, ∑ j : Fin n, qv d (f (min i j) (max i j)) * (x i * x j)
      = (∑ i : Fin n, ∑ j : Fin n, ra (f (min i j) (max i j)) * (x i * x j)) + Real.sqrt d * ∑ i : Fin n, ∑ j : Fin n, ir (f (min i j) (max i j)) * (x i * x j) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [qv, ra, ir]; ring
  rw [e]
  generalize (∑ i : Fin n, ∑ j : Fin n, ra (f (min i j) (max i j)) * (x i * x j)) = U at *
  generalize (∑ i : Fin n, ∑ j : Fin n, ir (f (min i j) (max i j)) * (x i * x j)) = V at *
  have : 0 < W.q * U + (Real.sqrt d * W.q) * V := by
    rcases le_total 0 V with hV | hV
    · nlinarith [mul_le_mul_of_nonneg_right k1 hV]
    · nlinarith [mul_le_mul_of_nonpos_right k2 hV]
  have h : 0 < W.q * (U + Real.sqrt d * V) := by linarith
  exact (mul_pos_iff_of_pos_left hq).mp h

/-- a matrix with the values of a symmetric positive form is positive definite -/
theorem QPos.posDef {n : ℕ} {g : ℕ → ℕ → ℝ} (h : QPos n g) : (Matrix.of fun i j : Fin n => g (min i j) (max i j)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j; simp [min_comm (j : ℕ) i, max_comm (j : ℕ) i]
  · have e : star x ⬝ᵥ (Matrix.of fun i j : Fin n => g (min i j) (max i j)).mulVec x = ∑ i : Fin n, ∑ j : Fin n, g (min i j) (max i j) * (x i * x j) := by
      simp only [dotProduct, Matrix.mulVec, mul_sum, star_trivial, Matrix.of_apply]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e]; exact h x hx

end LinesR4.LocalK
