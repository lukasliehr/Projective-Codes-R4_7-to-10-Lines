import LinesR4.Signs
import L7.Classes
import L7.Reference
import L7.Parameters

/-!
# Seven lines: the search

Every Gram matrix of seven lines with inner products between `-c` and `c`, `4 c² + c = 1`, has one of 54 sign patterns, up to numbering and the signs of the vectors. If the box trees exclude all of
them (`Trees7`), then every such matrix is in a contact neighbourhood (`search7`). This module also justifies the additional rows (`fits7`) and the scale of the trees (`scale7`).
-/

namespace LinesR4

/-- the scale of the box trees of 7 lines: `A7 / 4 ^ 8` is at most `1 / c`, see `scale7` -/
def A7 : ℕ := 167873

theorem fits7 : ∀ k < 54, rowsOf7 k = [] ∨ ∃ C : Cls 7 Unit, C.s = Signs.rep 7 Signs.masks7 k ∧ C.Ok ∧
    ∀ r ∈ rowsOf7 k, RowFits (fun _ : Unit => S7) (fun _ => 1) (fun _ => 20) A7 (4 ^ 8) C r := by
  intro k _
  have ne : ∀ m, k ≠ m → Nat.beq k m = false := fun m h => Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)
  by_cases h29 : k = 29
  · subst h29; exact .inr ⟨cls7_29, (rep_eq (by decide +kernel)).symm, cls7_29_ok, by decide +kernel⟩
  by_cases h38 : k = 38
  · subst h38; exact .inr ⟨cls7_38, (rep_eq (by decide +kernel)).symm, cls7_38_ok, by decide +kernel⟩
  exact .inl (by simp only [rowsOf7, ne _ h29, ne _ h38, cond_false])

/-- the box trees of all classes: no code with this sign pattern satisfies the rows -/
def Trees7 (c : ℝ) : Prop := ∀ k < 54, ∀ G, Code 7 c G →
  (∀ i j : Fin 7, i < j → 0 ≤ (if (Signs.entry 7 Signs.masks7 k).testBit (Signs.edge 7 i j) then -1 else 1 : ℝ) * G i j) → (∀ r ∈ rowsOf7 k, RowHolds 7 A7 r G) → False

theorem scale7 {c : ℝ} (h0 : 0 < c) (h : 4 * c ^ 2 + c = 1) : (A7 : ℝ) * c ≤ (4 ^ 8 : ℕ) := by
  have : c ≤ 65536 / 167873 := by
    by_contra g
    have := mul_pos (sub_pos.2 (not_le.1 g)) (add_pos h0 (show (0 : ℝ) < 65536 / 167873 by norm_num))
    nlinarith
  rw [le_div_iff₀ (by norm_num)] at this
  norm_num [A7]; linarith

theorem search7 {c : ℝ} (h0 : 0 < c) (h : 4 * c ^ 2 + c = 1) (tree : Trees7 c) : NoOther c (fun _ : Unit => S7) (fun _ => 1 / 20) := by
  have := noOther_of_trees (S := (fun _ : Unit => S7)) (tn := (fun _ => 1)) (td := (fun _ => 20)) Signs.cover7 (scale7 h0 h) (fun _ => by norm_num) fits7 tree
  convert this using 2 with r
  norm_num

end LinesR4
