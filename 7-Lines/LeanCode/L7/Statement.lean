import LinesR4.Definitions

/-!
# Seven lines: the statement in terms of inner products

The cosine `c7` of the least angle, the best configuration `lines7`, and the proposition `Lines7`: the inner products of any seven lines reach `c7` in absolute value, and they do not exceed it
exactly for the lines that are congruent to `lines7`.
-/

namespace LinesR4
open Real

/-- The smallest coherence of 7 lines, `0.3903…`; the angle is `67.02…°`. -/
noncomputable def c7 : ℝ := (√17 - 1) / 8

/-- Seven lines: four lines over the vertices of a regular tetrahedron, and three coordinate axes. -/
noncomputable def lines7 : Fin 7 → E4 :=
  let t := c7
  let h := √(1 - 3 * t ^ 2)
  ![!₂[t, t, t, h], !₂[t, -t, -t, h], !₂[-t, t, -t, h], !₂[-t, -t, t, h],
    !₂[1, 0, 0, 0], !₂[0, 1, 0, 0], !₂[0, 0, 1, 0]]

/-- **The optimal packing of 7 lines in `ℝ⁴`.** The lines `lines7` have coherence `c7 = (√17 - 1) / 8`, with 18 contacts. Any 7 lines have coherence at least `c7`,
and they have coherence at most `c7` exactly if they are congruent to `lines7`. -/
def Lines7 : Prop :=
  IsPacking lines7 c7 18 ∧
  ∀ Y : Fin 7 → E4, AreLines Y → CoherenceGE Y c7 ∧ (CoherenceLE Y c7 ↔ Congruent lines7 Y)

end LinesR4
