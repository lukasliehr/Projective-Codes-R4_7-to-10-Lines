import L9.Trees0
import L9.Trees1
import L9.Trees2
import L9.Trees3
import L9.Trees4
import L9.Trees5
import L9.Trees6
import L9.Trees7
import L9.Trees8
import L9.Trees9
import L9.Trees10
import L9.Trees11
import L9.Trees12
import L9.Trees13
import L9.Trees14
import L9.Trees15
import L9.Trees16
import L9.Trees17
import L9.Trees18

/-!
# Nine lines: the box trees of all sign classes

Every one of the 2038 sign classes is excluded by a box tree, with 10612 leaves in all.
-/

namespace LinesR4.Tree
set_option maxRecDepth 100000

/-- every one of the 2038 sign classes is excluded by a box tree (10612 leaves in all) -/
theorem done9 : ∀ k < 2038, Done par9 9 Signs.masks9 rowsOf9 k := by
  intro k hk
  by_cases h800 : k < 800
  · exact done_Trees9_0 k (by omega) h800
  by_cases h1600 : k < 1600
  · exact done_Trees9_1 k (by omega) h1600
  by_cases h1988 : k < 1988
  · exact done_Trees9_2 k (by omega) h1988
  by_cases h1989 : k < 1989
  · obtain rfl : k = 1988 := by omega
    exact done9_1988
  by_cases h2010 : k < 2010
  · exact done_Trees9_9 k (by omega) h2010
  by_cases h2011 : k < 2011
  · obtain rfl : k = 2010 := by omega
    exact done9_2010
  exact done_Trees9_18 k (by omega) hk

end LinesR4.Tree
