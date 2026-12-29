import LinesR4.Signs
import L8.Classes
import L8.Reference
import L8.Parameters

/-!
# Eight lines: the search

Every Gram matrix of eight lines with inner products between `-c` and `c`, `c² + 2 c = 1`, has one of 243 sign patterns, up to numbering and the signs of the vectors. If the box trees exclude all of
them (`Trees8`), then every such matrix is in a contact neighbourhood (`search8`). This module also justifies the additional rows (`fits8`) and the scale of the trees (`scale8`).
-/

namespace LinesR4

/-- the scale of the box trees of 8 lines: `A8 / 4 ^ 12` is at most `1 / c`, see `scale8` -/
def A8 : ℕ := 40503782

theorem fits8 : ∀ k < 243, rowsOf8 k = [] ∨ ∃ C : Cls 8 Unit, C.s = Signs.rep 8 Signs.masks8 k ∧ C.Ok ∧
    ∀ r ∈ rowsOf8 k, RowFits (fun _ : Unit => S8) (fun _ => 237) (fun _ => 1000) A8 (4 ^ 12) C r := by
  intro k _
  have ne : ∀ m, k ≠ m → Nat.beq k m = false := fun m h => Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)
  by_cases h227 : k = 227
  · subst h227; exact .inr ⟨cls8_227, (rep_eq (by decide +kernel)).symm, cls8_227_ok, by decide +kernel⟩
  exact .inl (by simp only [rowsOf8, ne _ h227, cond_false])

/-- the box trees of all classes: no code with this sign pattern satisfies the rows -/
def Trees8 (c : ℝ) : Prop := ∀ k < 243, ∀ G, Code 8 c G →
  (∀ i j : Fin 8, i < j → 0 ≤ (if (Signs.entry 8 Signs.masks8 k).testBit (Signs.edge 8 i j) then -1 else 1 : ℝ) * G i j) → (∀ r ∈ rowsOf8 k, RowHolds 8 A8 r G) → False

theorem scale8 {c : ℝ} (h0 : 0 < c) (h : c ^ 2 + 2 * c = 1) : (A8 : ℝ) * c ≤ (4 ^ 12 : ℕ) := by
  have : c ≤ 16777216 / 40503782 := by
    by_contra g
    have := mul_pos (sub_pos.2 (not_le.1 g)) (add_pos h0 (show (0 : ℝ) < 16777216 / 40503782 by norm_num))
    nlinarith
  rw [le_div_iff₀ (by norm_num)] at this
  norm_num [A8]; linarith

theorem search8 {c : ℝ} (h0 : 0 < c) (h : c ^ 2 + 2 * c = 1) (tree : Trees8 c) : NoOther c (fun _ : Unit => S8) (fun _ => 237 / 1000) := by
  have := noOther_of_trees (S := (fun _ : Unit => S8)) (tn := (fun _ => 237)) (td := (fun _ => 1000)) Signs.cover8 (scale8 h0 h) (fun _ => by norm_num) fits8 tree
  convert this using 2 with r
  norm_num

end LinesR4
