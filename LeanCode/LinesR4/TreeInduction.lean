import LinesR4.TreeChecker
import CAP.Core.PackedLemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Tactic.Linarith

/-!
# Induction over a box tree

If every accepted leaf excludes its box, then an accepted tree excludes its box. A box has 16 bits for each edge: 8 bits for the lower end and 8 bits for the upper end.
-/

namespace LinesR4.Tree
open CAP

/-- lower end of the box at the edge `e` -/
def loB (box e : ℕ) : ℕ := Nat.land (Nat.shiftRight box (16 * e)) 255
/-- upper end of the box at the edge `e` -/
def hiB (box e : ℕ) : ℕ := Nat.land (Nat.shiftRight box (16 * e + 8)) 255
/-- both ends -/
def v16 (box e : ℕ) : ℕ := Nat.land (Nat.shiftRight box (16 * e)) 65535

theorem v16_eq (box e : ℕ) : v16 box e = (box >>> (16 * e)) % 2 ^ 16 := Nat.and_two_pow_sub_one_eq_mod _ 16
theorem v16_lt (box e : ℕ) : v16 box e < 2 ^ 16 := by rw [v16_eq]; exact Nat.mod_lt _ (by norm_num)

theorem loB_eq (box e : ℕ) : loB box e = v16 box e % 2 ^ 8 := by
  rw [v16_eq, Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 8 ∣ 2 ^ 16)]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem hiB_eq (box e : ℕ) : hiB box e = v16 box e / 2 ^ 8 := by
  rw [v16_eq, show hiB box e = (box >>> (16 * e + 8)) % 2 ^ 8 from Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (box >>> (16 * e))]
  omega

/-- replacing the entry of the edge `e` -/
theorem v16_xor (box e j : ℕ) {w : ℕ} (hw : w < 2 ^ 16) :
    v16 (Nat.xor box (Nat.shiftLeft (Nat.xor (v16 box e) w) (16 * e))) j = if j = e then w else v16 box j := by
  have bit : ∀ b j i, (v16 b j).testBit i = (decide (i < 16) && b.testBit (16 * j + i)) := fun b j i => by
    rw [v16_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hv : Nat.xor (v16 box e) w < 2 ^ 16 := Nat.xor_lt_two_pow (v16_lt _ _) hw
  refine Nat.eq_of_testBit_eq fun i => ?_
  have sh : (Nat.xor box (Nat.shiftLeft (Nat.xor (v16 box e) w) (16 * e))).testBit (16 * j + i) =
      (box.testBit (16 * j + i) ^^ (decide (16 * j + i ≥ 16 * e) && (Nat.xor (v16 box e) w).testBit (16 * j + i - 16 * e))) := by
    rw [show Nat.xor box (Nat.shiftLeft (Nat.xor (v16 box e) w) (16 * e)) = box ^^^ (Nat.xor (v16 box e) w) <<< (16 * e) from rfl, Nat.testBit_xor, Nat.testBit_shiftLeft]
  rw [bit, sh]
  by_cases hi : i < 16
  · rcases lt_trichotomy j e with h | h | h
    · rw [if_neg h.ne, bit, decide_eq_false (show ¬ 16 * j + i ≥ 16 * e by omega)]; simp
    · subst h
      rw [if_pos rfl, decide_eq_true (show 16 * j + i ≥ 16 * j by omega), Nat.add_sub_cancel_left, show (Nat.xor (v16 box j) w).testBit i = ((v16 box j).testBit i ^^ w.testBit i) from Nat.testBit_xor _ _ _, bit,
        decide_eq_true hi]
      cases box.testBit (16 * j + i) <;> cases w.testBit i <;> rfl
    · have : (Nat.xor (v16 box e) w).testBit (16 * j + i - 16 * e) = false :=
        Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [if_neg h.ne', bit, this]; simp
  · rw [decide_eq_false hi, Bool.false_and]
    symm
    split_ifs
    · exact Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · rw [bit, decide_eq_false hi, Bool.false_and]

/-- `X` lies in the box -/
def InB (E : ℕ) (X : ℕ → ℝ) (box : ℕ) : Prop := ∀ e < E, (loB box e : ℝ) ≤ X e ∧ X e ≤ hiB box e

theorem InB.set {E : ℕ} {X : ℕ → ℝ} {box : ℕ} (h : InB E X box) (e lo hi : ℕ) (h1 : lo < 2 ^ 8) (h2 : hi < 2 ^ 8) (he : e < E → (lo : ℝ) ≤ X e ∧ X e ≤ hi) :
    InB E X (Nat.xor box (Nat.shiftLeft (Nat.xor (v16 box e) (Nat.add lo (Nat.shiftLeft hi 8))) (Nat.mul 16 e))) := by
  have w : Nat.add lo (Nat.shiftLeft hi 8) = lo + hi * 2 ^ 8 := congrArg (lo + ·) (Nat.shiftLeft_eq hi 8)
  intro j hj
  rw [loB_eq, hiB_eq, show Nat.mul 16 e = 16 * e from rfl, v16_xor _ _ _ (by rw [w]; omega)]
  by_cases g : j = e
  · subst g
    rw [if_pos rfl, w, show (lo + hi * 2 ^ 8) % 2 ^ 8 = lo by omega, show (lo + hi * 2 ^ 8) / 2 ^ 8 = hi by omega]; exact he hj
  · rw [if_neg g, ← loB_eq, ← hiB_eq]; exact h j hj

/-- **An accepted tree excludes its box**, if this is so for every accepted leaf. -/
theorem treeK_sound {P : Par} {sg : ℕ} {rows : List (ℕ × ℕ)} (X : ℕ → ℝ)
    (leaf : ∀ z box, leafK P sg rows box z = true → InB P.eds.length X box → False) :
    ∀ t box, treeK P sg rows t box = true → InB P.eds.length X box → False := by
  intro t
  induction t with
  | leaf z => exact fun box h hb => leaf z box h hb
  | node e l r ihl ihr =>
    intro box h hb
    obtain ⟨m, hm⟩ : ∃ m, m = Nat.div (Nat.add (Nat.land (v16 box e) 255) (Nat.shiftRight (v16 box e) 8)) 2 := ⟨_, rfl⟩
    have h' : Bool.rec (motive := fun _ => Bool) false
        (treeK P sg rows r (Nat.xor box (Nat.shiftLeft (Nat.xor (v16 box e) (Nat.add m (Nat.shiftLeft (Nat.shiftRight (v16 box e) 8) 8))) (Nat.mul 16 e))))
        (treeK P sg rows l (Nat.xor box (Nat.shiftLeft (Nat.xor (v16 box e) (Nat.add (Nat.land (v16 box e) 255) (Nat.shiftLeft m 8))) (Nat.mul 16 e)))) = true := by
      rw [hm]; exact h
    have lo : Nat.land (v16 box e) 255 = loB box e := by rw [loB_eq]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
    have hi : Nat.shiftRight (v16 box e) 8 = hiB box e := by rw [hiB_eq]; exact Nat.shiftRight_eq_div_pow _ _
    rw [lo, hi] at h' hm
    have l8 : loB box e < 2 ^ 8 := by rw [loB_eq]; exact Nat.mod_lt _ (by norm_num)
    have h8 : hiB box e < 2 ^ 8 := by rw [hiB_eq]; have := v16_lt box e; omega
    have m8 : m < 2 ^ 8 := by rw [hm]; show (loB box e + hiB box e) / 2 < 2 ^ 8; omega
    cases a : treeK P sg rows l (Nat.xor box (Nat.shiftLeft (Nat.xor (v16 box e) (Nat.add (loB box e) (Nat.shiftLeft m 8))) (Nat.mul 16 e))) with
    | false => rw [a] at h'; exact absurd (show false = true from h') (by decide)
    | true =>
      rw [a] at h'
      rcases le_total (X e) m with g | g
      · exact ihl _ a (hb.set e _ _ l8 m8 fun he => ⟨(hb e he).1, g⟩)
      · exact ihr _ h' (hb.set e _ _ m8 h8 fun he => ⟨g, (hb e he).2⟩)

theorem box0_in {P : Par} {X : ℕ → ℝ} (hg : P.g < 8) (h : ∀ e < P.eds.length, 0 ≤ X e ∧ X e ≤ 2 ^ P.g) : InB P.eds.length X (box0 P) := by
  intro e he
  have pw : 2 ^ (P.g + 8) < 2 ^ 16 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have b : box0 P = packSum 16 P.eds.length fun _ => 2 ^ (P.g + 8) := by
    rw [box0, ones_eq _ _ (by norm_num)]
    generalize P.eds.length = n
    simp only [packSum, Finset.mul_sum, one_mul]
  have v : v16 (box0 P) e = 2 ^ (P.g + 8) := by
    rw [show v16 (box0 P) e = slot 16 (box0 P) e from rfl, b, slot_packSum _ _ _ (fun _ _ => pw) _ he]
  rw [loB_eq, hiB_eq, v, Nat.pow_add, Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num)]
  simpa using h e he

end LinesR4.Tree
