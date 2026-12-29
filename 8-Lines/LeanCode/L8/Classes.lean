import LinesR4.SearchTrees

/-!
# Eight lines: the sign classes with additional rows

This module lists the positions in which the best configuration has the sign pattern of the class (`ms`). They give the additional rows of the box tree.
-/

namespace LinesR4

/-- class 227 of the 243 sign classes of 8 lines -/
def cls8_227 : Cls 8 Unit where
  s := pat 8 75704192
  ms := [((), ![0, 4, 5, 1, 6, 7, 2, 3], ![false, false, true, false, true, true, false, false])]
  es := []
  ws := []

theorem cls8_227_ok : cls8_227.Ok := by decide +kernel

end LinesR4
