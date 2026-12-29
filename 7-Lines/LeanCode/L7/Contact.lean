import LinesR4.Contact
import L7.Reference
import L7.ContactData

/-!
# Seven lines: the contact test

Let `G` be the Gram matrix of seven lines with inner products between `-c` and `c`, and let the sum of the deficits `c - S7 i j * G i j` at the 18 contacts be at most `1 / 20`.
Then `G` is the Gram matrix of `lines7`.
-/

namespace LinesR4
open LocalK

theorem near7 : ∀ c : ℝ, 0 < c → 4 * c ^ 2 + c = 1 → Near c (refG P7 Q7 c) S7 (1 / 20) := by
  intro c hc h
  refine near_refG cert7 (n := 7) (c₁ := 8) rfl check7 (by decide +kernel) tab7 (by decide +kernel) ?_ (by simp only [cert7]; norm_num)
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  simp only [cert7]; push_cast; linear_combination 16 * h

end LinesR4
