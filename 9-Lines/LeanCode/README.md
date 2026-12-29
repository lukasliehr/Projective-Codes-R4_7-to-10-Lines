# LeanCode

The Lean modules of the proof for 9 lines. They form the library `L9` with 29 modules, and they contain the data of the
certificates. The definitions, the checkers and the general theorems are in the folder [LeanCode](../../LeanCode) of the
repository.

| Module | Contents | Main declarations |
| --- | --- | --- |
| [Statement](L9/Statement.lean) | The cosine of the least angle, the ten lines, the configurations $X_1$ and $X_2$ (`lines9T` and `lines9A`), and the theorem in terms of inner products. | `LinesR4.c9`, `LinesR4.lines10`, `LinesR4.lines9T`, `LinesR4.lines9A`, `LinesR4.Lines9` |
| [Reference](L9/Reference.lean) | The inner products of the lines of $X_1$ and $X_2$, the 30 and 28 pairs of lines at the least angle, and the fact that $X_1$ and $X_2$ are not congruent. | `LinesR4.isPacking9T`, `LinesR4.isPacking9A`, `LinesR4.not_congruent9` |
| [Parameters](L9/Parameters.lean), [Classes](L9/Classes.lean) | The parameters of the box trees, and the additional inequalities for the three classes 1915, 1988 and 2010 of sign patterns. | |
| [Trees0](L9/Trees0.lean), [Trees1](L9/Trees1.lean), [Trees2](L9/Trees2.lean), [Trees9](L9/Trees9.lean), [Trees18](L9/Trees18.lean) | The box trees of 2036 of the 2038 classes. | |
| [Trees3](L9/Trees3.lean), [Trees4](L9/Trees4.lean), [Trees5](L9/Trees5.lean), [Trees6](L9/Trees6.lean), [Trees7](L9/Trees7.lean), [Trees8](L9/Trees8.lean) | The box tree of the class 1988 in several parts, with 3,242 leaves. | |
| [Trees10](L9/Trees10.lean), [Trees11](L9/Trees11.lean), [Trees12](L9/Trees12.lean), [Trees13](L9/Trees13.lean), [Trees14](L9/Trees14.lean), [Trees15](L9/Trees15.lean), [Trees16](L9/Trees16.lean), [Trees17](L9/Trees17.lean) | The box tree of the class 2010 in several parts, with 4,873 leaves. | |
| [Trees](L9/Trees.lean) | All box trees together, with 10,612 leaves in all. | `LinesR4.Tree.done9` |
| [Search](L9/Search.lean) | Every configuration with inner products of absolute value at most the cosine is in one of the two neighbourhoods of the next row, if the box trees are correct. | `LinesR4.search9` |
| [ContactDataT](L9/ContactDataT.lean), [ContactDataA](L9/ContactDataA.lean), [Contact](L9/Contact.lean) | The certificates of the contact tests, and the uniqueness of $X_1$ and of $X_2$ in a neighbourhood. | `LinesR4.near9` |
| [Proof](L9/Proof.lean) | The end of the proof. | `LinesR4.optimal9` |

A *leaf* of a box tree is a small box that is excluded by one inequality.

The showcase file [Showcase9_WithProofs.lean](../Showcase9_WithProofs.lean) imports `L9.Proof`, `LinesR4.LeastAngle` and
`LinesR4.Degrees` and translates `LinesR4.optimal9` into angles.
