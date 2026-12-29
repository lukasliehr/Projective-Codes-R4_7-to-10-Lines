import L9.Statement

/-!
# Ten lines: the statement in terms of inner products

The cosine `c9` of the least angle is the same as for nine lines, and the best configuration `lines10` is defined in `L9.Statement`. The proposition `Lines10` says that the inner products of any ten lines
reach `c9` in absolute value, and that they do not exceed it exactly for the lines that are congruent to `lines10`.
-/

namespace LinesR4
open Real

/-- **The optimal packing of 10 lines in `ℝ⁴`.** The lines `lines10` have coherence `c9 = (√13 - 1) / 6`, the same value as for 9 lines, with 36 contacts. Any 10 lines have
coherence at least `c9`, and they have coherence at most `c9` exactly if they are congruent to `lines10`. -/
def Lines10 : Prop :=
  IsPacking lines10 c9 36 ∧
  ∀ Y : Fin 10 → E4, AreLines Y → CoherenceGE Y c9 ∧ (CoherenceLE Y c9 ↔ Congruent lines10 Y)

end LinesR4
