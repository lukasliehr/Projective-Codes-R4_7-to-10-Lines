# The optimal packing of 10 lines

> This folder belongs to a [repository](../README.md) with optimal packings of lines in four-dimensional space, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**. The project homepage is [lean-geometry.com](https://lean-geometry.com).

This folder contains a Lean 4 formalization of the following theorem. Let $c=(\sqrt{13}-1)/6$. Among all sets
of 10 lines through the origin of $\mathbb{R}^4$, the lines through the points

```math
\begin{gathered}
\tfrac1{\sqrt3}(1,1,1,0),\quad \tfrac1{\sqrt3}(1,-1,-1,0),\quad \tfrac1{\sqrt3}(-1,1,-1,0),\quad \tfrac1{\sqrt3}(-1,-1,1,0),\\
(\pm\sqrt3\,c,0,0,\sqrt c),\quad (0,\pm\sqrt3\,c,0,\sqrt c),\quad (0,0,\pm\sqrt3\,c,\sqrt c).
\end{gathered}
```

have the greatest possible least angle, which is

```math
\arccos\frac{\sqrt{13}-1}{6}=64.2618766146\ldots^\circ ,
```

and up to orthogonal transformations they are the only 10 lines with this property. The first four lines are
the diagonals of a cube in the space of the first three coordinates. Each of them has the least angle with
each of the six further lines, and two further lines have it if they belong to different axes. So there are 36
pairs of lines at the least angle. For [9 lines](../9-Lines) the greatest least angle is the same.

![The best packing of 10 lines: a rotating ball that shows the lines as points and diameters, and arcs that join the lines at the least angle.](Visualization/10-lines.svg)

The figure shows the half of the sphere $S^3$ in which the last coordinate is not negative, projected to a
ball. A line is drawn as the point of this half where it meets the sphere, or as a diameter of the ball if its
last coordinate is zero. For every pair of lines at the least angle an arc of a great circle joins the two
lines. On $S^3$ these arcs have the same length; in the figure lengths are not true to scale. The six points
inside the ball are the vertices of a regular octahedron.

## Formalized theorem

`optimal_10_lines` is the Lean formulation of this theorem. The following declaration is from
[Showcase10.lean](Showcase10.lean), which contains all definitions that the statement uses and imports only
Mathlib. In it `X` is the configuration of these 10 lines, `contacts` is the list of the 36 pairs of lines at
the least angle, `leastAngle X` is the least angle in radians, and `inDegrees` converts an angle from radians
into degrees. `IsUniqueMaximizer X` says that no configuration has a greater least angle than `X`, and that
the configurations with the same least angle are those which arise from `X` by an orthogonal transformation
and a relabelling of the lines.

```lean
theorem optimal_10_lines :
    IsUniqueMaximizer X ∧
    leastAngle X = Real.arccos ((√13 - 1) / 6) ∧
    64.2618766146 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 64.2618766147 ∧
    ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

<table><tr><td>

**Dependencies:** The proof of `optimal_10_lines` in
[Showcase10_WithProofs.lean](Showcase10_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

The proof in mathematical language is in [AnalyticArguments](AnalyticArguments), and the Lean modules of the
proof, with the data of the certificates, are described in [LeanCode](LeanCode). The proof uses the theorem
for 9 lines from the folder [9-Lines](../9-Lines/LeanCode). The [README](../README.md#building) of the
repository gives the commands that build the case.
