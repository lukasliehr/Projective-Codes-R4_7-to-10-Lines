# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the arguments between the finite checks, the statements that the finite checks establish, and the names of the Lean theorems. |

The text covers the case of 9 lines from the beginning to the end.

* Section 1 states the theorem, which is the statement of [Showcase9.lean](../Showcase9.lean), describes the
  two configurations, and gives the structure of the proof. Lean files: `L9/Statement`, `L9/Reference`.
* Section 2 passes from the lines to their inner products, and back from the inner products to the lines and
  to the least angle. Lean files: `LinesR4/Gram`, `LinesR4/Congruence`, `LinesR4/LeastAngle`,
  `LinesR4/Degrees`.
* Section 3 classifies the signs of the inner products up to the numbering of the lines and the choice of the
  unit vectors. The result is a list of 2038 patterns. Lean files: `LinesR4/Signs…`.
* Section 4 proves an inequality for the inner products of vectors in $\mathbb{R}^4$ that excludes a whole box
  of possible inner products. Lean files: `LinesR4/Projection`, `LinesR4/RankTest`, `LinesR4/TreeLeaf`.
* Section 5 derives additional inequalities for three of the 2038 sign patterns: from the contact test for the
  two configurations, and from the choice of the numbering of the lines. Lean files: `LinesR4/SearchRows`,
  `LinesR4/SearchClasses`, `L9/Classes`, `L9/Parameters`.
* Section 6 describes the division into 10,612 boxes, each of which is excluded, and derives the theorem. Lean
  files: `LinesR4/Tree…`, `LinesR4/SearchTrees`, `L9/Trees…`, `L9/Search`.
* Section 7 proves the contact test, that is, the uniqueness of the two configurations in a neighbourhood, and
  describes the certificate for it. Lean files: `LinesR4/Contact…`, `L9/ContactData…`, `L9/Contact`.
* Section 8 compares the proof with the original proof, and contains the references.

The files `LinesR4/…` are in the folder [LeanCode](../../LeanCode/README.md) of the repository, the files
`L9/…` in the folder [LeanCode](../LeanCode/README.md) of this case. To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
