# LeanCode

The Lean modules of the proof for 10 lines. They form the library `L10` with 4 modules. The definitions, the checkers
and the general theorems are in the folder [LeanCode](../../LeanCode) of the repository.

| Module | Contents | Main declarations |
| --- | --- | --- |
| [Statement](L10/Statement.lean) | The theorem in terms of inner products. The ten lines are defined in the module `L9.Statement`. | `LinesR4.Lines10` |
| [Reference](L10/Reference.lean) | The 36 pairs of lines at the least angle. | `LinesR4.isPacking10` |
| [Extension](L10/Extension.lean) | If one of ten best lines is left out, the other nine are one of the two best configurations of 9 lines, and these nine lines determine the tenth one. | `LinesR4.missing_T`, `LinesR4.missing_A`, `LinesR4.ten_of_nine` |
| [Proof](L10/Proof.lean) | The end of the proof. | `LinesR4.optimal10` |

The proof uses the theorem `LinesR4.optimal9` for 9 lines, whose modules are in the folder
[9-Lines/LeanCode](../../9-Lines/LeanCode).

The showcase file [Showcase10_WithProofs.lean](../Showcase10_WithProofs.lean) imports `L10.Proof`, `LinesR4.LeastAngle` and
`LinesR4.Degrees` and translates `LinesR4.optimal10` into angles.
