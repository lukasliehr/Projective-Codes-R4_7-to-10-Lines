import LinesR4.Gram
import Mathlib.Data.Fin.VecNotation

/-!
# Integer tables of the Gram matrices of the best configurations

All inner products of the best configurations (the *references*) have the form `P i j / 3 + Q i j * c` with integers `P i j`, `Q i j` and the cosine `c` of the least angle (`refG`). The table `S` contains the sign of
the inner product at the pairs of lines at the least angle (the *contacts*), and `0` at all other pairs. `TabOk` lists the values that occur.
-/

namespace LinesR4

/-- the reference with the integer tables `P`, `Q` -/
noncomputable def refG {N : ℕ} (P Q : Fin N → Fin N → ℤ) (c : ℝ) : Fin N → Fin N → ℝ := fun i j => P i j / 3 + Q i j * c

/-- What we need of the tables: diagonal `1`; at a contact the value is `S c = ± c`; the other values are `0`, `-1/3`, `2c - 1`, `1 - 2c`. -/
def TabOk {N : ℕ} (S P Q : Fin N → Fin N → ℤ) : Prop :=
  ∀ i j, if i = j then P i j = 3 ∧ Q i j = 0 ∧ S i j = 0
    else (P i j = 0 ∧ Q i j = S i j ∧ (S i j = 1 ∨ S i j = -1)) ∨
      (S i j = 0 ∧ ((P i j = 0 ∧ Q i j = 0) ∨ (P i j = -1 ∧ Q i j = 0) ∨ (P i j = -3 ∧ Q i j = 2) ∨ (P i j = 3 ∧ Q i j = -2)))

instance {N : ℕ} (S P Q : Fin N → Fin N → ℤ) : Decidable (TabOk S P Q) := by unfold TabOk; infer_instance

end LinesR4
