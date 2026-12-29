import LinesR4.SearchClasses
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
# The additional rows of a sign class

For a Gram matrix outside of a contact neighbourhood the numbers `|G i j|` satisfy a linear inequality (`contact_row`). Together with the ordering rows these inequalities are the additional rows
of the box tree of a sign class.
-/

namespace LinesR4
open Finset

variable {N : ℕ} {c : ℝ}

/-- `∑ h i j * |G i j|` over the pairs `i < j` -/
def rowSum (h : Fin N → Fin N → ℤ) (G : Fin N → Fin N → ℝ) : ℝ := ∑ i, ∑ j, if i < j then (h i j : ℝ) * |G i j| else 0

theorem sum_pairs {f : Fin N → Fin N → ℝ} (h : ∀ i j, f i j = f j i) (d : ∀ i, f i i = 0) : ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by
  have e : ∀ i j, f i j = (if i < j then f i j else 0) + if j < i then f i j else 0 := fun i j => by
    rcases lt_trichotomy i j with g | g | g
    · rw [if_pos g, if_neg g.not_gt, add_zero]
    · subst g; rw [if_neg (lt_irrefl _), d]; simp
    · rw [if_neg g.not_gt, if_pos g, zero_add]
  have s : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h]
  calc ∑ i, ∑ j, f i j = ∑ i, ∑ j, ((if i < j then f i j else 0) + if j < i then f i j else 0) := sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j
    _ = _ := by simp only [sum_add_distrib]; rw [s]; ring

/-- The contact signs `D` belong to the sign pattern `s`: zero or the sign of the pattern. `n` is the number of contacts. -/
def ConOk (s : Fin N → Fin N → Bool) (D : Fin N → Fin N → ℤ) (n : ℤ) : Prop :=
  (∀ i j, D i j = D j i ∧ (i = j → D i j = 0) ∧ (D i j = 0 ∨ D i j = cond (s i j) (-1) 1)) ∧ (∑ i, ∑ j, if i < j then |D i j| else 0) = n

instance (s : Fin N → Fin N → Bool) (D : Fin N → Fin N → ℤ) (n : ℤ) : Decidable (ConOk s D n) := by unfold ConOk; infer_instance

/-- outside of a contact neighbourhood: `∑ |G i j| < n c - τ` over the contacts -/
theorem contact_row {s : Fin N → Fin N → Bool} {D : Fin N → Fin N → ℤ} {n : ℤ} {τ : ℝ} {G : Fin N → Fin N → ℝ} (hG : Code N c G) (hs : Pat s G)
    (ok : ConOk s D n) (h : 2 * τ < gap2 c D G) : rowSum (fun i j => |D i j|) G < n * c - τ := by
  have e : ∀ i j, |(D i j : ℝ)| * c - D i j * G i j = |(D i j : ℝ)| * (c - |G i j|) := fun i j => by
    rcases (ok.1 i j).2.2 with g | g
    · rw [g]; simp
    · have ij : i ≠ j := fun hij => by have := (ok.1 i j).2.1 hij; rw [g] at this; revert this; cases s i j <;> decide
      have p := hs i j ij
      rw [g]; revert p; cases s i j <;> intro p
      · simp only [sg, cond_false, one_mul] at p; simp [abs_of_nonneg p]
      · simp only [sg, cond_true, neg_one_mul, Left.nonneg_neg_iff] at p; simp [abs_of_nonpos p]
  have g : gap2 c D G = 2 * ∑ i, ∑ j, if i < j then |(D i j : ℝ)| * (c - |G i j|) else 0 := by
    rw [gap2]; simp only [e]
    refine sum_pairs (fun i j => ?_) fun i => ?_
    · rw [(ok.1 i j).1, hG.symm i j]
    · rw [(ok.1 i i).2.1 rfl]; simp
  have k : (∑ i, ∑ j, if i < j then |(D i j : ℝ)| * (c - |G i j|) else 0) = n * c - rowSum (fun i j => |D i j|) G := by
    rw [← ok.2, rowSum]; push_cast; rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · ring
    · ring
  rw [g, k] at h; linarith

/-- The contact row in the units of the box tree: `a c ≤ 1`, `x = a |G|`, all numbers scaled with `M`, `a = A / M`, `τ = p / q`. -/
theorem contact_row' {s : Fin N → Fin N → Bool} {D : Fin N → Fin N → ℤ} {n : ℤ} {G : Fin N → Fin N → ℝ} (hG : Code N c G) (hs : Pat s G)
    (ok : ConOk s D n) {p q A M b : ℕ} (hA : (A : ℝ) * c ≤ M) (hq : 0 < q) (hb : q * M * n ≤ q * b + A * p) (h : 2 * ((p : ℝ) / q) < gap2 c D G) :
    rowSum (fun i j => |D i j|) G * A ≤ b := by
  have r := (contact_row hG hs ok h).le
  have q' : (0 : ℝ) < q := by exact_mod_cast hq
  have hb' : (q : ℝ) * M * n ≤ q * b + A * p := by exact_mod_cast hb
  have n0 : (0 : ℝ) ≤ n := by
    rw [← ok.2]; exact_mod_cast sum_nonneg fun i _ => sum_nonneg fun j _ => by split_ifs; exacts [abs_nonneg _, le_rfl]
  have r1 := mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) A)
  have r2 := mul_le_mul_of_nonneg_left hA n0
  have r3 : (M : ℝ) * n - A * (p / q) ≤ b := by
    rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ q']
    have : (q : ℝ) * (b + A * (p / q)) = q * b + A * p := by field_simp
    rw [this]; linarith
  linarith

end LinesR4
