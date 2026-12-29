import L7.Trees0

/-!
# Seven lines: the box trees of all sign classes

Every one of the 54 sign classes is excluded by a box tree, with 111 leaves in all.
-/

namespace LinesR4.Tree
set_option maxRecDepth 100000

/-- every one of the 54 sign classes is excluded by a box tree (111 leaves in all) -/
theorem done7 : ∀ k < 54, Done par7 7 Signs.masks7 rowsOf7 k := by
  intro k hk
  exact done_Trees7_0 k (by omega) hk

end LinesR4.Tree
