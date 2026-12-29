import LinesR4.Definitions

/-!
# Eight lines: the statement in terms of inner products

The cosine `c8` of the least angle, the best configuration `lines8`, and the proposition `Lines8`: the inner products of any eight lines reach `c8` in absolute value, and they do not exceed it
exactly for the lines that are congruent to `lines8`.
-/

namespace LinesR4
open Real

/-- The smallest coherence of 8 lines, `0.4142…`; the angle is `65.53…°`. -/
noncomputable def c8 : ℝ := √2 - 1

/-- Eight lines in four pairs `u ± √c8 e`. The vectors `u` have the angles `0°, 45°, 90°, 135°` in the plane of the first two coordinates and the length `√(2 - √2)`;
`e` is the third unit vector for the first and the third pair, and the fourth unit vector for the second and the fourth pair. -/
noncomputable def lines8 : Fin 8 → E4 :=
  let a := √(2 - √2)
  let d := a / √2
  let b := √c8
  ![!₂[a, 0, b, 0], !₂[a, 0, -b, 0], !₂[d, d, 0, b], !₂[d, d, 0, -b],
    !₂[0, a, b, 0], !₂[0, a, -b, 0], !₂[-d, d, 0, b], !₂[-d, d, 0, -b]]

/-- **The optimal packing of 8 lines in `ℝ⁴`.** The lines `lines8` have coherence `c8 = √2 - 1`, with 24 contacts. Any 8 lines have coherence at least `c8`,
and they have coherence at most `c8` exactly if they are congruent to `lines8`. -/
def Lines8 : Prop :=
  IsPacking lines8 c8 24 ∧
  ∀ Y : Fin 8 → E4, AreLines Y → CoherenceGE Y c8 ∧ (CoherenceLE Y c8 ↔ Congruent lines8 Y)

end LinesR4
