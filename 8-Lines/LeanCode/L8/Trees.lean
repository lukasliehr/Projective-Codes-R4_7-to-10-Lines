import L8.Trees0

/-!
# Eight lines: the box trees of all sign classes

Every one of the 243 sign classes is excluded by a box tree, with 399 leaves in all.
-/

namespace LinesR4.Tree
set_option maxRecDepth 100000

/-- every one of the 243 sign classes is excluded by a box tree (399 leaves in all) -/
theorem done8 : ∀ k < 243, Done par8 8 Signs.masks8 rowsOf8 k := by
  intro k hk
  exact done_Trees8_0 k (by omega) hk

end LinesR4.Tree
