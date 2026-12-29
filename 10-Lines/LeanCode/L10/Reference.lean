import L9.Reference
import L10.Statement

/-!
# Ten lines: the inner products of the best configuration

The Gram matrix of `lines10` is computed in `L9.Reference` (`gram10`). Here follows the table of the 36 pairs of lines at the least angle (`isPacking10`).
-/

namespace LinesR4

/-- signs of the 36 contacts of `lines10`, `0` at the other pairs -/
def S10 : Fin 10 → Fin 10 → ℤ := ![![0, 0, 0, 0, 1, -1, 1, -1, 1, -1], ![0, 0, 0, 0, 1, -1, -1, 1, -1, 1], ![0, 0, 0, 0, -1, 1, 1, -1, -1, 1], ![0, 0, 0, 0, -1, 1, -1, 1, 1, -1], ![1, 1, -1, -1, 0, 0, 1, 1, 1, 1], ![-1, -1, 1, 1, 0, 0, 1, 1, 1, 1], ![1, -1, 1, -1, 1, 1, 0, 0, 1, 1], ![-1, 1, -1, 1, 1, 1, 0, 0, 1, 1], ![1, -1, -1, 1, 1, 1, 1, 1, 0, 0], ![-1, 1, 1, -1, 1, 1, 1, 1, 0, 0]]

theorem tab10 : TabOk S10 P10 Q10 := by decide +kernel

theorem isPacking10 : IsPacking lines10 c9 36 := isPacking_of_table gram10 tab10 c9_lo c9_hi (by decide +kernel) (by norm_num)

end LinesR4
