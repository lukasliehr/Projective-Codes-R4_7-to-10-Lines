# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the arguments between the finite checks, the statements that the finite checks establish, and the names of the Lean theorems. |

The text covers the case of 10 lines. It uses the theorem for 9 lines.

* Section 1 states the theorem, which is the statement of [Showcase10.lean](../Showcase10.lean), describes the
  configuration, and gives the structure of the proof. Lean files: `L10/Statement`, `L10/Reference`.
* Section 2 states the theorem for 9 lines, whose proof is described in the folder
  [AnalyticArguments](../../9-Lines/AnalyticArguments) for 9 lines. Lean files: `L9/Proof`.
* Section 3 shows that nine of the ten lines determine the tenth one, and derives the theorem. Lean files:
  `L10/Extension`, `L10/Proof`, `LinesR4/LeastAngle`.
* Section 4 compares the proof with the original proof, and contains the references.

The files `LinesR4/…` are in the folder [LeanCode](../../LeanCode/README.md) of the repository, the files
`L10/…` in the folder [LeanCode](../LeanCode/README.md) of this case, and the files `L9/…` in the folder
[LeanCode](../../9-Lines/LeanCode/README.md) for 9 lines. To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
