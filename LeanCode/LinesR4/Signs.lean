import LinesR4.SignsSound
import LinesR4.SignsCheck

/-!
# The classification of the sign patterns

Every sign pattern of 7, 8 or 9 lines is, up to numbering and the signs of the vectors, one of 54, 243 or 2038 patterns (`cover7`, `cover8`, `cover9`).
-/

namespace LinesR4.Signs
noncomputable section

private theorem cover2 : Covered 2 1 masks2 :=
  step (by decide) initial ok2
private theorem cover3 : Covered 3 2 masks3 :=
  step (by decide) cover2 ok3
private theorem cover4 : Covered 4 3 masks4 :=
  step (by decide) cover3 ok4
private theorem cover5 : Covered 5 7 masks5 :=
  step (by decide) cover4 ok5
private theorem cover6 : Covered 6 16 masks6 :=
  step (by decide) cover5 ok6
theorem cover7 : Covered 7 54 masks7 :=
  step (by decide) cover6 ok7
theorem cover8 : Covered 8 243 masks8 :=
  step (by decide) cover7 ok8
theorem cover9 : Covered 9 2038 masks9 :=
  step (by decide) cover8 ok9

end
end LinesR4.Signs
