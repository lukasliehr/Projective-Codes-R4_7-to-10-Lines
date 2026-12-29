import LinesR4.Contact
import L9.Reference
import L9.ContactDataT
import L9.ContactDataA

/-!
# Nine lines: the contact tests of the two configurations

Let `G` be the Gram matrix of nine lines with inner products between `-c` and `c`. If the sum of the deficits `c - S9T i j * G i j` at the 30 contacts of `lines9T` is at most `8 / 25`,
then `G` is the Gram matrix of `lines9T`. If the sum of the deficits `c - S9A i j * G i j` at the 28 contacts of `lines9A` is at most `4 / 25`, then `G` is the Gram matrix of `lines9A`.
-/

namespace LinesR4
open LocalK

theorem sqrt13 {c : ℝ} (hc : 0 < c) (h : 3 * c ^ 2 + c = 1) : Real.sqrt (13 : ℕ) = (6 : ℕ) * c + 1 := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  push_cast; linear_combination 12 * h

theorem near9 : ∀ c : ℝ, 0 < c → 3 * c ^ 2 + c = 1 → ∀ r, Near c (refG (P9 r) (Q9 r) c) (S9 r) (cond r (4 / 25) (8 / 25)) := by
  intro c hc h r
  cases r with
  | false => exact near_refG cert9T (n := 9) (P := P9T) (Q := Q9T) (S := S9T) (c₁ := 6) rfl check9T (by decide +kernel) tab9T (by decide +kernel) (sqrt13 hc h) (by simp only [cert9T, cond]; norm_num)
  | true => exact near_refG cert9A (n := 9) (P := P9A) (Q := Q9A) (S := S9A) (c₁ := 6) rfl check9A (by decide +kernel) tab9A (by decide +kernel) (sqrt13 hc h) (by simp only [cert9A, cond]; norm_num)

end LinesR4
