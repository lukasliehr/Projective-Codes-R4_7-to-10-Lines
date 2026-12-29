# LeanCode

The Lean modules of the proof for 7 lines. They form the library `L7` with 10 modules, and they contain the data of the
certificates. The definitions, the checkers and the general theorems are in the folder [LeanCode](../../LeanCode) of the
repository.

| Module | Contents | Main declarations |
| --- | --- | --- |
| [Statement](L7/Statement.lean) | The cosine of the least angle, the configuration $X$, and the theorem in terms of inner products. | `LinesR4.c7`, `LinesR4.lines7`, `LinesR4.Lines7` |
| [Reference](L7/Reference.lean) | The inner products of the lines of $X$, and the 18 pairs of lines at the least angle. | `LinesR4.gram7`, `LinesR4.isPacking7` |
| [Parameters](L7/Parameters.lean), [Classes](L7/Classes.lean) | The parameters of the box trees, and the additional inequalities for the two classes 29 and 38 of sign patterns. | |
| [Trees0](L7/Trees0.lean), [Trees](L7/Trees.lean) | The box trees of all 54 classes of sign patterns, with 111 leaves in all. | `LinesR4.Tree.done7` |
| [Search](L7/Search.lean) | Every configuration with inner products of absolute value at most the cosine is in the neighbourhood of $X$ of the next row, if the box trees are correct. | `LinesR4.search7` |
| [ContactData](L7/ContactData.lean), [Contact](L7/Contact.lean) | The certificate of the contact test, and the uniqueness of $X$ in a neighbourhood. | `LinesR4.near7` |
| [Proof](L7/Proof.lean) | The end of the proof. | `LinesR4.optimal7` |

A *leaf* of a box tree is a small box that is excluded by one inequality.

The showcase file [Showcase7_WithProofs.lean](../Showcase7_WithProofs.lean) imports `L7.Proof`, `LinesR4.LeastAngle` and
`LinesR4.Degrees` and translates `LinesR4.optimal7` into angles.
