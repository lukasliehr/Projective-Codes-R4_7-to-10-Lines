# LeanCode

The Lean modules that are common to all cases, 43 modules in the libraries [LinesR4](LinesR4), [CAP](CAP) and
[CAPNumeral](CAPNumeral). The modules of a single case are in the folder `LeanCode` of this case:
[7 lines](../7-Lines/LeanCode), [8 lines](../8-Lines/LeanCode), [9 lines](../9-Lines/LeanCode) and
[10 lines](../10-Lines/LeanCode).

The proofs work with inner products in place of angles. The *coherence* of a set of lines is the largest number
$\lvert\langle x_i,x_j\rangle\rvert$ for two of its unit vectors, that is, the cosine of the least angle. So the
greatest least angle belongs to the smallest coherence. The *Gram matrix* of the lines consists of all inner products
$\langle x_i,x_j\rangle$.

## Lines, Gram matrices and angles

| Module | Contents | Main declarations |
| --- | --- | --- |
| [Definitions](LinesR4/Definitions.lean) | Sets of $n$ lines, their coherence, congruent sets of lines, and the statement that a configuration has a given coherence and a given number of pairs of lines at the least angle. | `LinesR4.AreLines`, `LinesR4.CoherenceLE`, `LinesR4.Congruent`, `LinesR4.IsPacking` |
| [Gram](LinesR4/Gram.lean) | The Gram matrix of $n$ lines, changes of the numbering and of the unit vectors, and the two parts of each proof: the search, which leads to a neighbourhood of a best configuration, and the uniqueness in this neighbourhood. | `LinesR4.Code`, `LinesR4.NoOther`, `LinesR4.Near`, `LinesR4.unique_of` |
| [Table](LinesR4/Table.lean) | The Gram matrices of the best configurations as tables of integers. | `LinesR4.refG`, `LinesR4.TabOk` |
| [Congruence](LinesR4/Congruence.lean) | Two configurations are congruent exactly when their Gram matrices agree up to numbering and signs. Optimality and uniqueness follow from the statement about Gram matrices. | `LinesR4.exists_isometry`, `LinesR4.congruent_iff`, `LinesR4.optimal_of_unique` |
| [LeastAngle](LinesR4/LeastAngle.lean) | The translation between inner products and the least angle. | `LinesR4.LeastAngle.le_least_iff`, `LinesR4.LeastAngle.least_eq`, `LinesR4.LeastAngle.greatest` |
| [Degrees](LinesR4/Degrees.lean) | Decimals of an angle in degrees. | `LinesR4.degrees_between` |

## Signs of the inner products

| Module | Contents | Main declarations |
| --- | --- | --- |
| [SignsData](LinesR4/SignsData.lean) | One sign pattern for each class of sign patterns of up to 9 lines. Two patterns are in the same class if they differ by the numbering of the lines and the choice of the unit vectors. | |
| [SignsChecker](LinesR4/SignsChecker.lean), [SignsCheck](LinesR4/SignsCheck.lean) | The checker for these lists, and its evaluation. | |
| [SignsSound](LinesR4/SignsSound.lean) | An accepted list for $n+1$ lines contains all classes, if the list for $n$ lines does. | `LinesR4.Signs.Covered`, `LinesR4.Signs.step` |
| [Signs](LinesR4/Signs.lean) | There are at most 54, 243 and 2038 classes for 7, 8 and 9 lines. | `LinesR4.Signs.cover7`, `LinesR4.Signs.cover8`, `LinesR4.Signs.cover9` |

## Box trees

For every class of sign patterns a stored tree divides the box of all possible absolute values of the inner products
into smaller boxes, and in each small box an inequality shows that it contains no Gram matrix of lines in $\mathbb{R}^4$.

| Module | Contents | Main declarations |
| --- | --- | --- |
| [Projection](LinesR4/Projection.lean), [RankTest](LinesR4/RankTest.lean) | Two inequalities for the Gram matrix of $n$ vectors of $\mathbb{R}^4$: one because its rank is at most four, and one because it is positive semidefinite. | `LinesR4.exists_proj`, `LinesR4.rank_ineq`, `LinesR4.trace_ineq` |
| [TreeChecker](LinesR4/TreeChecker.lean) | The checker for a tree. | `LinesR4.Tree.classK` |
| [TreeText](LinesR4/TreeText.lean) | The notation `tree%` for a tree that is written as a string. | |
| [TreePack](LinesR4/TreePack.lean), [TreeLoops](LinesR4/TreeLoops.lean) | The numbers that the checker computes, written as sums over pairs of lines. | |
| [TreeInduction](LinesR4/TreeInduction.lean), [TreeLeaf](LinesR4/TreeLeaf.lean) | If every small box is excluded, the whole box is excluded; the inequality for one small box. | `LinesR4.Tree.treeK_sound`, `LinesR4.leaf_real` |
| [TreeSound](LinesR4/TreeSound.lean) | The checker is sound: an accepted tree excludes its sign pattern. | `LinesR4.Tree.no_code` |
| [TreeClasses](LinesR4/TreeClasses.lean) | The trees of many sign patterns together, and one tree in several parts. | `LinesR4.Tree.listK_done`, `LinesR4.Tree.treeK_node` |

## The search

| Module | Contents | Main declarations |
| --- | --- | --- |
| [SearchClasses](LinesR4/SearchClasses.lean) | From the classes of sign patterns to all Gram matrices. If a class has symmetries, a numbering with certain least inner products may be chosen. | `LinesR4.noOther_of` |
| [SearchRows](LinesR4/SearchRows.lean) | Outside of the neighbourhoods of the best configurations the inner products satisfy additional linear inequalities. | `LinesR4.contact_row` |
| [SearchTrees](LinesR4/SearchTrees.lean) | The result of the search from its certificates. | `LinesR4.noOther_of_trees` |

## Uniqueness in a neighbourhood

In a neighbourhood of a best configuration, which is given by the sum of the differences to the coherence over its pairs
of lines at the least angle, there is no other Gram matrix. This is the *contact test*; a *contact* is a pair of lines
at the least angle.

| Module | Contents | Main declarations |
| --- | --- | --- |
| [ContactRank](LinesR4/ContactRank.lean) | An inequality for the difference of the Gram matrices of two configurations in $\mathbb{R}^4$. | `LinesR4.rank_core`, `LinesR4.weighted_rank` |
| [ContactForm](LinesR4/ContactForm.lean), [ContactPairs](LinesR4/ContactPairs.lean) | A quadratic form of this difference is not positive. So the difference is zero if the form is positive definite. | `LinesR4.form_nonpos` |
| [ContactChecker](LinesR4/ContactChecker.lean) | The checker for a certificate, which shows that the form is positive definite. | |
| [ContactArith](LinesR4/ContactArith.lean), [ContactSound](LinesR4/ContactSound.lean) | The checker is sound. | |
| [Contact](LinesR4/Contact.lean) | Every Gram matrix in the neighbourhood is the one of the best configuration. | `LinesR4.LocalK.near_refG` |

## Lean4CAP

The folders [CAP](CAP) and [CAPNumeral](CAPNumeral) contain modules of Lukas Liehr's library Lean4CAP, with unchanged
code: vectors that are stored in one natural number (`CAP.Core`, `CAP.Lanes`), a checker for positive definite matrices
of integers (`CAP.PSD`), computations with the numbers $a+b\sqrt d$ (`CAP.NumberField`), and the notation `hex%` for
long numbers (`CAPNumeral.Hex`). These modules are complete here: apart from Mathlib, nothing in this repository imports
a module from outside of it.

## Checkers and soundness theorems

A checker is a function with values in `Bool` that computes with natural numbers and integers. A certificate is accepted by
a theorem `check data = true := by decide +kernel`, which the Lean kernel proves by evaluating the checker; the soundness
theorem of the checker turns this into a mathematical statement. The certificates are strings and numbers in the Lean modules
of the cases. The notations `tree%` and `hex%` only write terms, which the kernel checks like every other term. No file of the
libraries uses `native_decide`, `sorry` or an additional axiom.

## Building

The modules are built together with a case. The [README](../README.md#building) of the repository gives the commands.
