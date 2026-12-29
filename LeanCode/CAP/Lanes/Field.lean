module

public import CAP.Core.Packed
public import CAP.Core.PackedLemmas
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring

/-!
# Fields of width `w` in a natural number: every operation acts on all fields at once

`slot w X j` is the field `j` of `X`. The kernel evaluates one operation on a number with many thousands of fields by one
operation of the library for large numbers. The lemmas of this file say what such an operation does in every field.
-/

@[expose] public section

namespace CAP.Lanes

open CAP

theorem slot_testBit (w X j i : ℕ) : (slot w X j).testBit i = (decide (i < w) && X.testBit (w * j + i)) := by
  rw [slot_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

theorem slot_land (w X Y j : ℕ) : slot w (Nat.land X Y) j = Nat.land (slot w X j) (slot w Y j) := by
  apply Nat.eq_of_testBit_eq
  intro i
  show (slot w (X &&& Y) j).testBit i = (slot w X j &&& slot w Y j).testBit i
  rw [Nat.testBit_and, slot_testBit, slot_testBit, slot_testBit, Nat.testBit_and]
  cases decide (i < w) <;> simp

theorem slot_lor (w X Y j : ℕ) : slot w (Nat.lor X Y) j = Nat.lor (slot w X j) (slot w Y j) := by
  apply Nat.eq_of_testBit_eq
  intro i
  show (slot w (X ||| Y) j).testBit i = (slot w X j ||| slot w Y j).testBit i
  rw [Nat.testBit_or, slot_testBit, slot_testBit, slot_testBit, Nat.testBit_or]
  cases decide (i < w) <;> simp

theorem slot_xor (w X Y j : ℕ) : slot w (Nat.xor X Y) j = Nat.xor (slot w X j) (slot w Y j) := by
  apply Nat.eq_of_testBit_eq
  intro i
  show (slot w (X ^^^ Y) j).testBit i = (slot w X j ^^^ slot w Y j).testBit i
  rw [Nat.testBit_xor, slot_testBit, slot_testBit, slot_testBit, Nat.testBit_xor]
  cases decide (i < w) <;> simp

/-- A shift by whole fields. -/
theorem slot_shr (w X k j : ℕ) : slot w (Nat.shiftRight X (w * k)) j = slot w X (j + k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  show (slot w (X >>> (w * k)) j).testBit i = _
  rw [slot_testBit, slot_testBit, Nat.testBit_shiftRight]
  congr 2; ring

theorem slot_shl (w X k j : ℕ) : slot w (Nat.shiftLeft X (w * k)) j = if k ≤ j then slot w X (j - k) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  show (slot w (X <<< (w * k)) j).testBit i = _
  rw [slot_testBit, Nat.testBit_shiftLeft]
  by_cases hi : i < w
  · by_cases h : k ≤ j
    · rw [if_pos h, slot_testBit]
      have e : w * k ≤ w * j + i := (Nat.mul_le_mul_left w h).trans (Nat.le_add_right _ _)
      have e' : w * j + i - w * k = w * (j - k) + i := by
        rw [Nat.mul_sub]
        have := Nat.mul_le_mul_left w h
        omega
      simp [hi, e, e']
    · rw [if_neg h]
      have : ¬ w * k ≤ w * j + i := by
        have h1 : j + 1 ≤ k := by omega
        have := Nat.mul_le_mul_left w h1
        rw [Nat.mul_succ] at this
        omega
      simp [this]
  · have : (if k ≤ j then slot w X (j - k) else 0).testBit i = false := by
      split_ifs
      · rw [slot_testBit]; simp [hi]
      · simp
    simp [hi, this]

theorem slot_zero (w j : ℕ) : slot w 0 j = 0 := by simp [slot_eq]

/-- `ones` is periodic. -/
theorem slot_ones {w L j : ℕ} (hw : 0 < w) (hj : j < L) : slot w (ones w L) j = 1 := by
  rw [ones_eq w L hw, slot_packSum w L _ (fun _ _ => Nat.one_lt_two_pow hw.ne') j hj]

theorem slot_const {w L j c : ℕ} (hw : 0 < w) (hc : c < 2 ^ w) (hj : j < L) : slot w (Nat.mul c (ones w L)) j = c := by
  show slot w (c * ones w L) j = c
  rw [ones_eq w L hw, ← packSum_const, slot_packSum w L _ (fun _ _ => hc) j hj]

theorem ones_lt (w L : ℕ) (hw : 0 < w) : ones w L < 2 ^ (w * L) := by
  rw [ones_eq w L hw]
  exact packSum_lt w L _ fun _ _ => Nat.one_lt_two_pow hw.ne'

theorem ones_testBit {w L k : ℕ} (hw : 0 < w) : (ones w L).testBit k = (decide (k < w * L) && decide (k % w = 0)) := by
  by_cases h : k < w * L
  · have hj : k / w < L := Nat.div_lt_of_lt_mul h
    have hi : k % w < w := Nat.mod_lt _ hw
    have e := slot_testBit w (ones w L) (k / w) (k % w)
    rw [slot_ones hw hj, Nat.div_add_mod] at e
    simp only [hi, decide_true, Bool.true_and] at e
    rw [← e]
    simp only [h, decide_true, Bool.true_and]
    by_cases h0 : k % w = 0
    · rw [h0]; rfl
    · rw [Bool.eq_false_iff.mpr fun h' => h0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h')]
      simp [h0]
  · rw [Nat.testBit_lt_two_pow ((ones_lt w L hw).trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp h)))]
    simp [h]

/-! ## Arithmetic: the operations are exact in a field if no field below it overflows -/

theorem mod_pack (w X j : ℕ) : X % 2 ^ (w * j) = packSum w j (slot w X) := by
  have h : X % 2 ^ (w * j) < 2 ^ (w * j) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [← packSum_slot w j _ h]
  exact packSum_congr w j fun i hi => slot_mod w X j i hi

theorem slot_of_mod {w X j : ℕ} {f : ℕ → ℕ} (hf : ∀ i, i ≤ j → f i < 2 ^ w)
    (h : X % 2 ^ (w * (j + 1)) = packSum w (j + 1) f % 2 ^ (w * (j + 1))) : slot w X j = f j := by
  rw [← slot_mod w X (j + 1) j (Nat.lt_succ_self j), h, slot_mod w _ (j + 1) j (Nat.lt_succ_self j),
    slot_packSum w (j + 1) f (fun i hi => hf i (Nat.le_of_lt_succ hi)) j (Nat.lt_succ_self j)]

theorem slot_add {w X Y j : ℕ} (h : ∀ i, i ≤ j → slot w X i + slot w Y i < 2 ^ w) :
    slot w (Nat.add X Y) j = slot w X j + slot w Y j := by
  refine slot_of_mod (f := fun i => slot w X i + slot w Y i) h ?_
  show (X + Y) % _ = _
  rw [packSum_add, Nat.add_mod X Y, mod_pack w X, mod_pack w Y]

theorem slot_mul {w c X j : ℕ} (h : ∀ i, i ≤ j → c * slot w X i < 2 ^ w) : slot w (Nat.mul c X) j = c * slot w X j := by
  refine slot_of_mod (f := fun i => c * slot w X i) h ?_
  show (c * X) % _ = _
  rw [packSum_mul, ← mod_pack w X (j + 1), Nat.mul_mod_mod]

/-- Subtraction for numbers with `L` fields. -/
theorem slot_sub {w L X Y j : ℕ} (hX : X < 2 ^ (w * L)) (hY : Y < 2 ^ (w * L)) (hj : j < L)
    (h : ∀ i, i < L → slot w Y i ≤ slot w X i) : slot w (Nat.sub X Y) j = slot w X j - slot w Y j := by
  show slot w (X - Y) j = _
  conv_lhs => rw [← packSum_slot w L X hX, ← packSum_slot w L Y hY]
  rw [packSum_sub w L _ _ h, slot_packSum w L _ _ j hj]
  exact fun i _ => (Nat.sub_le _ _).trans_lt (slot_lt w X i)

/-- One bit of every field, times a constant. -/
theorem slot_bit {w L X i c j : ℕ} (hc : c < 2 ^ w) (hi : i < w) (hj : j < L) :
    slot w (Nat.mul c (Nat.land (Nat.shiftRight X i) (ones w L))) j = if (slot w X j).testBit i then c else 0 := by
  have hw : 0 < w := by omega
  have e : Nat.land (Nat.shiftRight X i) (ones w L) = packSum w L fun j => if (slot w X j).testBit i then 1 else 0 := by
    have hl : Nat.land (Nat.shiftRight X i) (ones w L) < 2 ^ (w * L) :=
      lt_of_le_of_lt Nat.and_le_right (ones_lt w L hw)
    rw [← packSum_slot w L _ hl]
    refine packSum_congr w L fun k hk => ?_
    rw [slot_land, slot_ones hw hk]
    show slot w (X >>> i) k &&& 1 = _
    rw [Nat.and_one_is_mod, slot_testBit]
    have hb : (slot w (X >>> i) k).testBit 0 = X.testBit (w * k + i) := by
      rw [slot_testBit, Nat.testBit_shiftRight]; simp [hw, Nat.add_comm]
    have hm := Nat.testBit_zero (slot w (X >>> i) k)
    rw [hb] at hm
    simp only [hi, decide_true, Bool.true_and]
    rcases Nat.mod_two_eq_zero_or_one (slot w (X >>> i) k) with h | h <;> simp [h, hm]
  rw [e]
  show slot w (c * packSum w L _) j = _
  rw [← packSum_mul, slot_packSum w L _ _ j hj]
  · split_ifs <;> simp
  · intro k _
    show c * (if _ then 1 else 0) < 2 ^ w
    split_ifs
    · simpa using hc
    · simp

/-- The bits `b, b + 1, …` of every field, masked. -/
theorem slot_shr_land {w L X b m j : ℕ} (hw : 0 < w) (hm : m * 2 ^ b < 2 ^ w) (hj : j < L) :
    slot w (Nat.land (Nat.shiftRight X b) (Nat.mul m (ones w L))) j = slot w X j / 2 ^ b % 2 ^ w &&& m := by
  have hm' : m < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos b)) hm
  rw [slot_land, slot_const hw hm' hj]
  apply Nat.eq_of_testBit_eq
  intro i
  show (slot w (X >>> b) j &&& m).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_and, slot_testBit, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    slot_testBit]
  by_cases hi : m.testBit i
  · have h1 : i + b < w := by
      by_contra hn
      have h2 : 2 ^ i ≤ m := Nat.ge_two_pow_of_testBit hi
      have h3 : 2 ^ w ≤ 2 ^ (i + b) := Nat.pow_le_pow_right (by decide) (not_lt.mp hn)
      rw [pow_add] at h3
      exact absurd (h3.trans (Nat.mul_le_mul_right _ h2)) (not_le.mpr hm)
    rw [show b + (w * j + i) = w * j + (i + b) by ring]
    simp [hi, h1, show i < w by omega]
  · simp [hi]

theorem slot_beq {w X Y j : ℕ} (h : Nat.beq X Y = true) : slot w X j = slot w Y j := by
  rw [Nat.eq_of_beq_eq_true h]

end CAP.Lanes
