import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card

/-!
# Lines in `ℝ⁴` and their inner products

A line through the origin of `ℝ⁴` is given by a unit vector `x`, with either sign, and the angle between the lines through `x` and `y` is `arccos |⟪x, y⟫|`. The *coherence* of `N` lines
`X 0, …, X (N - 1)` is the largest number `|⟪X i, X j⟫|` with `i ≠ j`. The least angle is as large as possible exactly if the coherence is as small as possible. The proofs use the statements of this
module about inner products, and `LinesR4.LeastAngle` translates them into angles.
-/

open Real
open scoped RealInnerProductSpace

namespace LinesR4

/-- The Euclidean space `ℝ⁴`. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {N : ℕ}

/-- `X` is a list of `N` unit vectors. They stand for `N` lines through the origin. -/
def AreLines (X : Fin N → E4) : Prop := ∀ i, ‖X i‖ = 1

/-- The coherence of `X` is at most `c`: two different lines have an angle of at least `arccos c`. -/
def CoherenceLE (X : Fin N → E4) (c : ℝ) : Prop := ∀ i j, i ≠ j → |⟪X i, X j⟫| ≤ c

/-- The coherence of `X` is at least `c`: some two different lines have an angle of at most `arccos c`. -/
def CoherenceGE (X : Fin N → E4) (c : ℝ) : Prop := ∃ i j, i ≠ j ∧ c ≤ |⟪X i, X j⟫|

/-- The contacts of `X` at coherence `c`: the pairs of lines with the angle `arccos c`. -/
def contacts (X : Fin N → E4) (c : ℝ) : Set (Fin N × Fin N) := {p | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}

/-- `Y` consists of the same lines as `X`, up to an orthogonal transformation `R` of `ℝ⁴`:
the lines may be renumbered (`σ`), and each unit vector may be replaced by its negative (`ε`). -/
def Congruent (X Y : Fin N → E4) : Prop :=
  ∃ (R : E4 ≃ₗᵢ[ℝ] E4) (σ : Equiv.Perm (Fin N)) (ε : Fin N → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • R (X (σ i))

/-- `X` consists of `N` lines with coherence exactly `c`, which is attained by exactly `k ≥ 1` pairs of lines. -/
def IsPacking (X : Fin N → E4) (c : ℝ) (k : ℕ) : Prop :=
  AreLines X ∧ CoherenceLE X c ∧ (contacts X c).ncard = k ∧ 1 ≤ k

end LinesR4
