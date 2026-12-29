import LinesR4.SearchTrees

/-!
# Nine lines: the sign classes with additional rows

In a class with symmetries the box tree uses the numbering for which some chosen inner products are least in absolute value. This module lists the symmetries of the sign patterns that are
used for these ordering rows (`ws`, for the pairs `es`), and the positions in which a best configuration has the sign pattern of the class (`ms`). The kernel checks that the symmetries preserve the
sign pattern (`cls9_…_ok`).
-/

namespace LinesR4

/-- class 1915 of the 2038 sign classes of 9 lines -/
def cls9_1915 : Cls 9 Bool where
  s := pat 9 47803113216
  ms := []
  es := [(0, 2), (0, 3)]
  ws := [⟨0, ![0, 1, 3, 2, 5, 4, 6, 7, 8], ![false, false, false, false, false, false, false, false, false]⟩, ⟨0, ![1, 0, 2, 3, 4, 5, 6, 8, 7], ![false, false, true, true, true, true, true, false, false]⟩, ⟨0, ![1, 0, 3, 2, 5, 4, 6, 8, 7], ![false, false, true, true, true, true, true, false, false]⟩, ⟨1, ![2, 3, 0, 1, 7, 8, 6, 4, 5], ![false, true, false, true, true, false, false, true, false]⟩]

theorem cls9_1915_ok : cls9_1915.Ok := by decide +kernel

/-- class 1988 of the 2038 sign classes of 9 lines -/
def cls9_1988 : Cls 9 Bool where
  s := pat 9 37279796992
  ms := [(false, ![3, 4, 5, 6, 7, 8, 0, 1, 2], ![false, true, false, false, false, false, false, true, true])]
  es := [(0, 1), (2, 3), (0, 3)]
  ws := [⟨0, ![2, 3, 0, 1, 4, 5, 7, 6, 8], ![false, true, false, true, false, false, true, true, false]⟩, ⟨0, ![4, 5, 0, 1, 2, 3, 8, 6, 7], ![false, true, false, true, false, false, true, true, false]⟩, ⟨1, ![0, 1, 4, 5, 2, 3, 6, 8, 7], ![false, false, false, false, false, false, false, false, false]⟩, ⟨2, ![1, 0, 3, 2, 5, 4, 6, 7, 8], ![false, false, true, true, true, true, false, false, false]⟩]

theorem cls9_1988_ok : cls9_1988.Ok := by decide +kernel

/-- class 2010 of the 2038 sign classes of 9 lines -/
def cls9_2010 : Cls 9 Bool where
  s := pat 9 37212688128
  ms := [(true, ![0, 1, 2, 3, 5, 4, 6, 7, 8], ![false, true, true, true, true, false, false, true, false]), (true, ![4, 6, 7, 5, 1, 2, 0, 3, 8], ![false, false, false, true, false, true, false, true, false])]
  es := [(0, 3), (4, 5), (0, 1)]
  ws := [⟨0, ![1, 0, 3, 2, 5, 4, 6, 7, 8], ![false, false, true, true, true, true, false, false, false]⟩, ⟨0, ![4, 6, 7, 5, 0, 3, 1, 2, 8], ![false, true, false, false, false, false, true, false, true]⟩, ⟨0, ![6, 4, 5, 7, 3, 0, 1, 2, 8], ![false, true, false, false, false, false, false, true, false]⟩, ⟨1, ![0, 2, 1, 3, 7, 6, 5, 4, 8], ![false, false, false, false, false, false, false, false, false]⟩, ⟨2, ![3, 2, 1, 0, 5, 4, 7, 6, 8], ![false, true, true, false, false, false, false, false, true]⟩]

theorem cls9_2010_ok : cls9_2010.Ok := by decide +kernel

end LinesR4
