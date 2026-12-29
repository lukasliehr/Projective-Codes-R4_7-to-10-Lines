import L10.Extension
import L9.Proof

/-!
# Ten lines: the end of the proof

The theorem `optimal10 : Lines10` follows from the theorem for nine lines.
-/

namespace LinesR4

/-- **The optimal packing of 10 lines in `ℝ⁴`**; the statement `Lines10` is explained in `L10.Statement`. It follows from the theorem for 9 lines without further computation. -/
theorem optimal10 : Lines10 := ten_of_nine optimal9

end LinesR4
