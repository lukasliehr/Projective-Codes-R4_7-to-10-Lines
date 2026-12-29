import LinesR4.SearchTrees

/-!
# Seven lines: the sign classes with additional rows

This module lists the positions in which the best configuration has the sign pattern of the class (`ms`). They give the additional rows of the box tree.
-/

namespace LinesR4

/-- class 29 of the 54 sign classes of 7 lines -/
def cls7_29 : Cls 7 Unit where
  s := pat 7 220096
  ms := [((), ![3, 6, 5, 4, 2, 1, 0], ![false, false, true, true, false, false, false])]
  es := []
  ws := []

theorem cls7_29_ok : cls7_29.Ok := by decide +kernel

/-- class 38 of the 54 sign classes of 7 lines -/
def cls7_38 : Cls 7 Unit where
  s := pat 7 805824
  ms := [((), ![3, 6, 5, 2, 4, 1, 0], ![false, false, true, false, true, false, false]), ((), ![6, 3, 2, 5, 1, 4, 0], ![false, false, true, false, true, false, false])]
  es := []
  ws := []

theorem cls7_38_ok : cls7_38.Ok := by decide +kernel

end LinesR4
