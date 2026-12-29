# The optimal packings of 9 lines

> This folder belongs to a [repository](../README.md) with optimal packings of lines in four-dimensional space, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**. The project homepage is [lean-geometry.com](https://lean-geometry.com).

This folder contains a Lean 4 formalization of the following theorem. Let $c=(\sqrt{13}-1)/6$, and consider
the ten lines through the points

```math
\begin{gathered}
\tfrac1{\sqrt3}(1,1,1,0),\quad \tfrac1{\sqrt3}(1,-1,-1,0),\quad \tfrac1{\sqrt3}(-1,1,-1,0),\quad \tfrac1{\sqrt3}(-1,-1,1,0),\\
(\pm\sqrt3\,c,0,0,\sqrt c),\quad (0,\pm\sqrt3\,c,0,\sqrt c),\quad (0,0,\pm\sqrt3\,c,\sqrt c).
\end{gathered}
```

The first four lines are the diagonals of a cube in the space of the first three coordinates. Let $X_1$ be the
set of 9 lines that remains if the first diagonal is left out, and $X_2$ the one that remains if the last one
of the six further lines is left out. Among all sets of 9 lines through the origin of $\mathbb{R}^4$, both
have the greatest possible least angle, which is

```math
\arccos\frac{\sqrt{13}-1}{6}=64.2618766146\ldots^\circ ,
```

and up to orthogonal transformations they are the only sets of 9 lines with this property. In $X_1$ there are
30 pairs of lines at the least angle, and in $X_2$ there are 28, so that $X_1$ and $X_2$ do not arise from
each other by an orthogonal transformation. The ten lines together are the
[best packing of 10 lines](../10-Lines), with the same least angle.

![The two best packings of 9 lines: two rotating balls that show the lines as points and diameters, arcs that join the lines at the least angle, and the missing tenth line dashed.](Visualization/9-lines.svg)

The figure shows the two packings. Each ball is the half of the sphere $S^3$ in which the last coordinate is
not negative, projected to three dimensions. A line is drawn as the point of this half where it meets the
sphere, or as a diameter of the ball if its last coordinate is zero. For every pair of lines at the least
angle an arc of a great circle joins the two lines. On $S^3$ these arcs have the same length; in the figure
lengths are not true to scale. The missing tenth line is drawn dashed.

## Formalized theorem

`optimal_9_lines` is the Lean formulation of this theorem. The following declaration is from
[Showcase9.lean](Showcase9.lean), which contains all definitions that the statement uses and imports only
Mathlib. In it `X₁` and `X₂` are the two configurations, `contacts₁` and `contacts₂` are the lists of the 30
and 28 pairs of lines at the least angle, `leastAngle X₁` is the least angle in radians, and `inDegrees`
converts an angle from radians into degrees. `IsMaximizer Y` says that no configuration has a greater least
angle than `Y`, and `Congruent Y X₁` says that the lines of `Y` arise from those of `X₁` by an orthogonal
transformation and a relabelling.

```lean
theorem optimal_9_lines :
    IsMaximizer X₁ ∧ IsMaximizer X₂ ∧ ¬ Congruent X₁ X₂ ∧
    (∀ Y, IsMaximizer Y ↔ Congruent Y X₁ ∨ Congruent Y X₂) ∧
    leastAngle X₁ = Real.arccos ((√13 - 1) / 6) ∧ leastAngle X₂ = leastAngle X₁ ∧
    64.2618766146 < inDegrees (leastAngle X₁) ∧ inDegrees (leastAngle X₁) < 64.2618766147 ∧
    (∀ i j, i < j → (IsContact X₁ i j ↔ (i, j) ∈ contacts₁)) ∧
    ∀ i j, i < j → (IsContact X₂ i j ↔ (i, j) ∈ contacts₂)
```

<table><tr><td>

**Dependencies:** The proof of `optimal_9_lines` in
[Showcase9_WithProofs.lean](Showcase9_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

The proof in mathematical language is in [AnalyticArguments](AnalyticArguments), and the Lean modules of the
proof, with the data of the certificates, are described in [LeanCode](LeanCode). The
[README](../README.md#building) of the repository gives the commands that build the case.
