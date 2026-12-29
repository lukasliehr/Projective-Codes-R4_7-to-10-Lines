import LinesR4.Contact
import L8.Reference
import L8.ContactData

/-!
# Eight lines: the contact test

Let `G` be the Gram matrix of eight lines with inner products between `-c` and `c`, and let the sum of the deficits `c - S8 i j * G i j` at the 24 contacts be at most `237 / 1000`.
Then `G` is the Gram matrix of `lines8`.
-/

namespace LinesR4
open LocalK

theorem near8 : ∀ c : ℝ, 0 < c → c ^ 2 + 2 * c = 1 → Near c (refG P8 Q8 c) S8 (237 / 1000) := by
  intro c hc h
  refine near_refG cert8 (n := 8) (c₁ := 1) rfl check8 (by decide +kernel) tab8 (by decide +kernel) ?_ (by simp only [cert8]; norm_num)
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  simp only [cert8]; push_cast; linear_combination h

end LinesR4
