# LeanCode

The Lean modules of the proof for 8 lines. They form the library `L8` with 10 modules, and they contain the data of the
certificates. The definitions, the checkers and the general theorems are in the folder [LeanCode](../../LeanCode) of the
repository.

| Module | Contents | Main declarations |
| --- | --- | --- |
| [Statement](L8/Statement.lean) | The cosine of the least angle, the configuration $X$, and the theorem in terms of inner products. | `LinesR4.c8`, `LinesR4.lines8`, `LinesR4.Lines8` |
| [Reference](L8/Reference.lean) | The inner products of the lines of $X$, and the 24 pairs of lines at the least angle. | `LinesR4.gram8`, `LinesR4.isPacking8` |
| [Parameters](L8/Parameters.lean), [Classes](L8/Classes.lean) | The parameters of the box trees, and the additional inequalities for the class 227 of sign patterns. | |
| [Trees0](L8/Trees0.lean), [Trees](L8/Trees.lean) | The box trees of all 243 classes of sign patterns, with 399 leaves in all. | `LinesR4.Tree.done8` |
| [Search](L8/Search.lean) | Every configuration with inner products of absolute value at most the cosine is in the neighbourhood of $X$ of the next row, if the box trees are correct. | `LinesR4.search8` |
| [ContactData](L8/ContactData.lean), [Contact](L8/Contact.lean) | The certificate of the contact test, and the uniqueness of $X$ in a neighbourhood. | `LinesR4.near8` |
| [Proof](L8/Proof.lean) | The end of the proof. | `LinesR4.optimal8` |

A *leaf* of a box tree is a small box that is excluded by one inequality.

The showcase file [Showcase8_WithProofs.lean](../Showcase8_WithProofs.lean) imports `L8.Proof`, `LinesR4.LeastAngle` and
`LinesR4.Degrees` and translates `LinesR4.optimal8` into angles.
