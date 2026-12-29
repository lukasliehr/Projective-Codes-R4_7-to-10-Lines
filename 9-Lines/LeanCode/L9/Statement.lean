import LinesR4.Definitions

/-!
# Nine lines: the statement in terms of inner products

The cosine `c9` of the least angle, the ten lines `lines10`, and the two best configurations of nine lines, which arise from them if one line is left out. The proposition `Lines9` says that the inner
products of any nine lines reach `c9` in absolute value, and that they do not exceed it exactly for the lines that are congruent to one of the two configurations.
-/

namespace LinesR4
open Real

/-- The smallest coherence of 9 lines and also of 10 lines, `0.4342…`; the angle is `64.26…°`. -/
noncomputable def c9 : ℝ := (√13 - 1) / 6

/-- Ten lines: the four lines through opposite vertices of a cube in the space of the first three coordinates (*tetrahedral lines*),
and two lines over each of the three axes of the cube (*axial lines*). -/
noncomputable def lines10 : Fin 10 → E4 :=
  let q := 1 / √3
  let p := √3 * c9
  let h := √c9
  ![!₂[q, q, q, 0], !₂[q, -q, -q, 0], !₂[-q, q, -q, 0], !₂[-q, -q, q, 0],
    !₂[p, 0, 0, h], !₂[-p, 0, 0, h], !₂[0, p, 0, h], !₂[0, -p, 0, h], !₂[0, 0, p, h], !₂[0, 0, -p, h]]

/-- Nine lines: the first line of `lines10`, a tetrahedral line, is left out. -/
noncomputable def lines9T : Fin 9 → E4 := fun i => lines10 i.succ

/-- Nine lines: the last line of `lines10`, an axial line, is left out. -/
noncomputable def lines9A : Fin 9 → E4 := fun i => lines10 i.castSucc

/-- **The two optimal packings of 9 lines in `ℝ⁴`.** The lines `lines9T` and `lines9A` have coherence `c9 = (√13 - 1) / 6`, with 30 and 28 contacts, and they are not congruent.
Any 9 lines have coherence at least `c9`, and they have coherence at most `c9` exactly if they are congruent to `lines9T` or to `lines9A`. -/
def Lines9 : Prop :=
  IsPacking lines9T c9 30 ∧ IsPacking lines9A c9 28 ∧ ¬ Congruent lines9T lines9A ∧
  ∀ Y : Fin 9 → E4, AreLines Y → CoherenceGE Y c9 ∧ (CoherenceLE Y c9 ↔ Congruent lines9T Y ∨ Congruent lines9A Y)

end LinesR4
