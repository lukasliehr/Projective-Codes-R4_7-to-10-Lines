# The optimal packing of 8 lines

> This folder belongs to a [repository](../README.md) with optimal packings of lines in four-dimensional space, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**. The project homepage is [lean-geometry.com](https://lean-geometry.com).

This folder contains a Lean 4 formalization of the following theorem. Let $a=\sqrt{2-\sqrt2}$ and
$b=\sqrt{\sqrt2-1}$. Among all sets of 8 lines through the origin of $\mathbb{R}^4$, the lines through the
points

```math
(a,0,\pm b,0),\qquad \bigl(\tfrac{a}{\sqrt2},\tfrac{a}{\sqrt2},0,\pm b\bigr),\qquad
(0,a,\pm b,0),\qquad \bigl(-\tfrac{a}{\sqrt2},\tfrac{a}{\sqrt2},0,\pm b\bigr)
```

have the greatest possible least angle, which is

```math
\arccos\bigl(\sqrt2-1\bigr)=65.5301994792\ldots^\circ ,
```

and up to orthogonal transformations they are the only 8 lines with this property. The two signs of $b$ give a
pair of lines. Two lines have the least angle exactly when they belong to different ones of these four pairs,
so there are 24 pairs of lines at the least angle.

![The best packing of 8 lines: a rotating torus with the 16 points where the lines meet the unit sphere, and curves that join the lines at the least angle.](Visualization/8-lines.svg)

The lines meet the sphere $S^3$ in 16 points $(z,w)\in\mathbb{C}^2$ with $|z|=a$ and $|w|=b$. The figure shows
this torus as a torus of revolution: the phase of $z$ is the angle about the axis, and the phase of $w$ is the
angle around the tube. Lengths are not true to scale. The four pairs of lines have different colours, and the
points of the second line of a pair have a white centre. For every pair of lines at the least angle two
opposite curves on the torus join the points of the two lines.

## Formalized theorem

`optimal_8_lines` is the Lean formulation of this theorem. The following declaration is from
[Showcase8.lean](Showcase8.lean), which contains all definitions that the statement uses and imports only
Mathlib. In it `X` is the configuration of these 8 lines, `contacts` is the list of the 24 pairs of lines at
the least angle, `leastAngle X` is the least angle in radians, and `inDegrees` converts an angle from radians
into degrees. `IsUniqueMaximizer X` says that no configuration has a greater least angle than `X`, and that
the configurations with the same least angle are those which arise from `X` by an orthogonal transformation
and a relabelling of the lines.

```lean
theorem optimal_8_lines :
    IsUniqueMaximizer X ∧
    leastAngle X = Real.arccos (√2 - 1) ∧
    65.5301994792 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 65.5301994793 ∧
    ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

<table><tr><td>

**Dependencies:** The proof of `optimal_8_lines` in
[Showcase8_WithProofs.lean](Showcase8_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

The proof in mathematical language is in [AnalyticArguments](AnalyticArguments), and the Lean modules of the
proof, with the data of the certificates, are described in [LeanCode](LeanCode). The
[README](../README.md#building) of the repository gives the commands that build the case.
