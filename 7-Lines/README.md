# The optimal packing of 7 lines

> This folder belongs to a [repository](../README.md) with optimal packings of lines in four-dimensional space, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**. The project homepage is [lean-geometry.com](https://lean-geometry.com).

This folder contains a Lean 4 formalization of the following theorem. Let $c=(\sqrt{17}-1)/8$ and
$h=\sqrt{1-3c^2}$. Among all sets of 7 lines through the origin of $\mathbb{R}^4$, the lines through the
points

```math
\begin{gathered}
(c,c,c,h),\quad (c,-c,-c,h),\quad (-c,c,-c,h),\quad (-c,-c,c,h),\\
(1,0,0,0),\quad (0,1,0,0),\quad (0,0,1,0)
\end{gathered}
```

have the greatest possible least angle, which is

```math
\arccos\frac{\sqrt{17}-1}{8}=67.0213433082\ldots^\circ ,
```

and up to orthogonal transformations they are the only 7 lines with this property. The last three lines are
pairwise orthogonal, and all the other 18 pairs of lines have the least angle.

![The best packing of 7 lines: a rotating ball that shows the lines as points and diameters, and arcs that join the lines at the least angle.](Visualization/7-lines.svg)

The figure shows the half of the sphere $S^3$ in which the last coordinate is not negative, projected to a
ball. A line is drawn as the point of this half where it meets the sphere, or as a diameter of the ball if its
last coordinate is zero. For every pair of lines at the least angle an arc of a great circle joins the two
lines. On $S^3$ these arcs have the same length; in the figure lengths are not true to scale. The four points
inside the ball are the vertices of a regular tetrahedron.

## Formalized theorem

`optimal_7_lines` is the Lean formulation of this theorem. The following declaration is from
[Showcase7.lean](Showcase7.lean), which contains all definitions that the statement uses and imports only
Mathlib. In it `X` is the configuration of these 7 lines, `contacts` is the list of the 18 pairs of lines at
the least angle, `leastAngle X` is the least angle in radians, and `inDegrees` converts an angle from radians
into degrees. `IsUniqueMaximizer X` says that no configuration has a greater least angle than `X`, and that
the configurations with the same least angle are those which arise from `X` by an orthogonal transformation
and a relabelling of the lines.

```lean
theorem optimal_7_lines :
    IsUniqueMaximizer X ∧
    leastAngle X = Real.arccos ((√17 - 1) / 8) ∧
    67.0213433082 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 67.0213433083 ∧
    ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

<table><tr><td>

**Dependencies:** The proof of `optimal_7_lines` in
[Showcase7_WithProofs.lean](Showcase7_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

The proof in mathematical language is in [AnalyticArguments](AnalyticArguments), and the Lean modules of the
proof, with the data of the certificates, are described in [LeanCode](LeanCode). The
[README](../README.md#building) of the repository gives the commands that build the case.
