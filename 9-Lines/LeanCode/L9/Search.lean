import LinesR4.Signs
import L9.Classes
import L9.Reference
import L9.Parameters

/-!
# Nine lines: the search

Every Gram matrix of nine lines with inner products between `-c` and `c`, `3 c² + c = 1`, has one of 2038 sign patterns, up to numbering and the signs of the vectors. If the box trees exclude all of
them (`Trees9`), then every such matrix is in a contact neighbourhood (`search9`). This module also justifies the additional rows (`fits9`) and the scale of the trees (`scale9`).
-/

namespace LinesR4

/-- the scale of the box trees of 9 lines: `A9 / 4 ^ 12` is at most `1 / c`, see `scale9` -/
def A9 : ℕ := 38634164

theorem fits9 : ∀ k < 2038, rowsOf9 k = [] ∨ ∃ C : Cls 9 Bool, C.s = Signs.rep 9 Signs.masks9 k ∧ C.Ok ∧
    ∀ r ∈ rowsOf9 k, RowFits S9 (fun r => cond r 4 8) (fun _ => 25) A9 (4 ^ 12) C r := by
  intro k _
  have ne : ∀ m, k ≠ m → Nat.beq k m = false := fun m h => Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)
  by_cases h1915 : k = 1915
  · subst h1915; exact .inr ⟨cls9_1915, (rep_eq (by decide +kernel)).symm, cls9_1915_ok, by decide +kernel⟩
  by_cases h1988 : k = 1988
  · subst h1988; exact .inr ⟨cls9_1988, (rep_eq (by decide +kernel)).symm, cls9_1988_ok, by decide +kernel⟩
  by_cases h2010 : k = 2010
  · subst h2010; exact .inr ⟨cls9_2010, (rep_eq (by decide +kernel)).symm, cls9_2010_ok, by decide +kernel⟩
  exact .inl (by simp only [rowsOf9, ne _ h1915, ne _ h1988, ne _ h2010, cond_false])

/-- the box trees of all classes: no code with this sign pattern satisfies the rows -/
def Trees9 (c : ℝ) : Prop := ∀ k < 2038, ∀ G, Code 9 c G →
  (∀ i j : Fin 9, i < j → 0 ≤ (if (Signs.entry 9 Signs.masks9 k).testBit (Signs.edge 9 i j) then -1 else 1 : ℝ) * G i j) → (∀ r ∈ rowsOf9 k, RowHolds 9 A9 r G) → False

theorem scale9 {c : ℝ} (h0 : 0 < c) (h : 3 * c ^ 2 + c = 1) : (A9 : ℝ) * c ≤ (4 ^ 12 : ℕ) := by
  have : c ≤ 16777216 / 38634164 := by
    by_contra g
    have := mul_pos (sub_pos.2 (not_le.1 g)) (add_pos h0 (show (0 : ℝ) < 16777216 / 38634164 by norm_num))
    nlinarith
  rw [le_div_iff₀ (by norm_num)] at this
  norm_num [A9]; linarith

theorem search9 {c : ℝ} (h0 : 0 < c) (h : 3 * c ^ 2 + c = 1) (tree : Trees9 c) : NoOther c S9 (fun r => cond r (4 / 25) (8 / 25)) := by
  have := noOther_of_trees (S := S9) (tn := (fun r => cond r 4 8)) (td := (fun _ => 25)) Signs.cover9 (scale9 h0 h) (fun _ => by norm_num) fits9 tree
  convert this using 2 with r
  cases r <;> norm_num

end LinesR4
