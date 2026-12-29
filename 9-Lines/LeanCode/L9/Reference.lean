import LinesR4.Congruence
import L9.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Nine lines: the inner products of the two best configurations

The Gram matrices of `lines9T` and `lines9A` are given by integer tables (`gram9T`, `gram9A`). In the first configuration 30 pairs of lines are at the least angle, in the second one 28 pairs. The two
configurations are not congruent (`not_congruent9`): the sums of the squares of their inner products are different. The cosine `c9` is the positive solution of `3 c² + c = 1`.
-/

namespace LinesR4
open Finset
open scoped RealInnerProductSpace

/-- `G10 i j = P10 i j / 3 + Q10 i j * c` -/
def P10 : Fin 10 → Fin 10 → ℤ := ![![3, -1, -1, -1, 0, 0, 0, 0, 0, 0], ![-1, 3, -1, -1, 0, 0, 0, 0, 0, 0], ![-1, -1, 3, -1, 0, 0, 0, 0, 0, 0], ![-1, -1, -1, 3, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 3, -3, 0, 0, 0, 0], ![0, 0, 0, 0, -3, 3, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 3, -3, 0, 0], ![0, 0, 0, 0, 0, 0, -3, 3, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 3, -3], ![0, 0, 0, 0, 0, 0, 0, 0, -3, 3]]

@[inherit_doc P10] def Q10 : Fin 10 → Fin 10 → ℤ := ![![0, 0, 0, 0, 1, -1, 1, -1, 1, -1], ![0, 0, 0, 0, 1, -1, -1, 1, -1, 1], ![0, 0, 0, 0, -1, 1, 1, -1, -1, 1], ![0, 0, 0, 0, -1, 1, -1, 1, 1, -1], ![1, 1, -1, -1, 0, 2, 1, 1, 1, 1], ![-1, -1, 1, 1, 2, 0, 1, 1, 1, 1], ![1, -1, 1, -1, 1, 1, 0, 2, 1, 1], ![-1, 1, -1, 1, 1, 1, 2, 0, 1, 1], ![1, -1, -1, 1, 1, 1, 1, 1, 0, 2], ![-1, 1, 1, -1, 1, 1, 1, 1, 2, 0]]

/-- signs of the 30 contacts of `lines9T`, `0` at the other pairs -/
def S9T : Fin 9 → Fin 9 → ℤ := ![![0, 0, 0, 1, -1, -1, 1, -1, 1], ![0, 0, 0, -1, 1, 1, -1, -1, 1], ![0, 0, 0, -1, 1, -1, 1, 1, -1], ![1, -1, -1, 0, 0, 1, 1, 1, 1], ![-1, 1, 1, 0, 0, 1, 1, 1, 1], ![-1, 1, -1, 1, 1, 0, 0, 1, 1], ![1, -1, 1, 1, 1, 0, 0, 1, 1], ![-1, -1, 1, 1, 1, 1, 1, 0, 0], ![1, 1, -1, 1, 1, 1, 1, 0, 0]]

/-- `G9T i j = P9T i j / 3 + Q9T i j * c` -/
def P9T : Fin 9 → Fin 9 → ℤ := ![![3, -1, -1, 0, 0, 0, 0, 0, 0], ![-1, 3, -1, 0, 0, 0, 0, 0, 0], ![-1, -1, 3, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 3, -3, 0, 0, 0, 0], ![0, 0, 0, -3, 3, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 3, -3, 0, 0], ![0, 0, 0, 0, 0, -3, 3, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 3, -3], ![0, 0, 0, 0, 0, 0, 0, -3, 3]]

@[inherit_doc P9T] def Q9T : Fin 9 → Fin 9 → ℤ := ![![0, 0, 0, 1, -1, -1, 1, -1, 1], ![0, 0, 0, -1, 1, 1, -1, -1, 1], ![0, 0, 0, -1, 1, -1, 1, 1, -1], ![1, -1, -1, 0, 2, 1, 1, 1, 1], ![-1, 1, 1, 2, 0, 1, 1, 1, 1], ![-1, 1, -1, 1, 1, 0, 2, 1, 1], ![1, -1, 1, 1, 1, 2, 0, 1, 1], ![-1, -1, 1, 1, 1, 1, 1, 0, 2], ![1, 1, -1, 1, 1, 1, 1, 2, 0]]

/-- signs of the 28 contacts of `lines9A`, `0` at the other pairs -/
def S9A : Fin 9 → Fin 9 → ℤ := ![![0, 0, 0, 0, 1, -1, 1, -1, 1], ![0, 0, 0, 0, 1, -1, -1, 1, -1], ![0, 0, 0, 0, -1, 1, 1, -1, -1], ![0, 0, 0, 0, -1, 1, -1, 1, 1], ![1, 1, -1, -1, 0, 0, 1, 1, 1], ![-1, -1, 1, 1, 0, 0, 1, 1, 1], ![1, -1, 1, -1, 1, 1, 0, 0, 1], ![-1, 1, -1, 1, 1, 1, 0, 0, 1], ![1, -1, -1, 1, 1, 1, 1, 1, 0]]

/-- `G9A i j = P9A i j / 3 + Q9A i j * c` -/
def P9A : Fin 9 → Fin 9 → ℤ := ![![3, -1, -1, -1, 0, 0, 0, 0, 0], ![-1, 3, -1, -1, 0, 0, 0, 0, 0], ![-1, -1, 3, -1, 0, 0, 0, 0, 0], ![-1, -1, -1, 3, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 3, -3, 0, 0, 0], ![0, 0, 0, 0, -3, 3, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 3, -3, 0], ![0, 0, 0, 0, 0, 0, -3, 3, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 3]]

@[inherit_doc P9A] def Q9A : Fin 9 → Fin 9 → ℤ := ![![0, 0, 0, 0, 1, -1, 1, -1, 1], ![0, 0, 0, 0, 1, -1, -1, 1, -1], ![0, 0, 0, 0, -1, 1, 1, -1, -1], ![0, 0, 0, 0, -1, 1, -1, 1, 1], ![1, 1, -1, -1, 0, 2, 1, 1, 1], ![-1, -1, 1, 1, 2, 0, 1, 1, 1], ![1, -1, 1, -1, 1, 1, 0, 2, 1], ![-1, 1, -1, 1, 1, 1, 2, 0, 1], ![1, -1, -1, 1, 1, 1, 1, 1, 0]]

/-- the two references for nine lines: `false` = `lines9T`, `true` = `lines9A` -/
def S9 (r : Bool) : Fin 9 → Fin 9 → ℤ := cond r S9A S9T

@[inherit_doc S9] def P9 (r : Bool) : Fin 9 → Fin 9 → ℤ := cond r P9A P9T

@[inherit_doc S9] def Q9 (r : Bool) : Fin 9 → Fin 9 → ℤ := cond r Q9A Q9T

theorem tab9T : TabOk S9T P9T Q9T := by decide +kernel

theorem tab9A : TabOk S9A P9A Q9A := by decide +kernel

theorem c9_eq : 3 * c9 ^ 2 + c9 = 1 := by have := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num); unfold c9; linear_combination (1 / 12) * this

theorem c9_bd : 0.434 < c9 ∧ c9 < 0.435 := by
  have h1 : 3.605 < √13 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √13 < 3.606 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold c9; constructor <;> linarith

theorem c9_pos : 0 < c9 := by linarith [c9_bd.1]

theorem c9_lo : 1 / 3 < c9 := by linarith [c9_bd.1]

theorem c9_hi : c9 < 1 / 2 := by linarith [c9_bd.2]

/-- `lines10` with free numbers -/
def mk10 (q p h : ℝ) : Fin 10 → E4 :=
  ![!₂[q, q, q, 0], !₂[q, -q, -q, 0], !₂[-q, q, -q, 0], !₂[-q, -q, q, 0],
    !₂[p, 0, 0, h], !₂[-p, 0, 0, h], !₂[0, p, 0, h], !₂[0, -p, 0, h], !₂[0, 0, p, h], !₂[0, 0, -p, h]]

theorem mk10_gram {q p h c : ℝ} (hq : q * q = 1 / 3) (hp : p * p = 1 - c) (hqp : q * p = c) (hh : h * h = c) (i j : Fin 10) :
    ⟪mk10 q p h i, mk10 q p h j⟫ = P10 i j / 3 + Q10 i j * c := by
  rw [inner_sum4, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [mk10, P10, Q10] <;> linarith

/-- the numbers in `lines10` -/
theorem num10 : 1 / √3 * (1 / √3) = 1 / 3 ∧ √3 * c9 * (√3 * c9) = 1 - c9 ∧ 1 / √3 * (√3 * c9) = c9 ∧ √c9 * √c9 = c9 := by
  have s3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have p3 : √3 ≠ 0 := by intro h; rw [h] at s3; norm_num at s3
  refine ⟨by rw [div_mul_div_comm, s3]; norm_num, ?_, by rw [← mul_assoc, one_div, inv_mul_cancel₀ p3, one_mul], Real.mul_self_sqrt (by linarith [c9_bd.1])⟩
  have := c9_eq
  linear_combination c9 ^ 2 * s3 + this

theorem gram10 : gramE lines10 = refG P10 Q10 c9 := by
  funext i j
  obtain ⟨a, b, c, d⟩ := num10
  exact mk10_gram a b c d i j

theorem tab9T_eq : ∀ i j : Fin 9, P9T i j = P10 i.succ j.succ ∧ Q9T i j = Q10 i.succ j.succ := by decide +kernel

theorem tab9A_eq : ∀ i j : Fin 9, P9A i j = P10 i.castSucc j.castSucc ∧ Q9A i j = Q10 i.castSucc j.castSucc := by decide +kernel

theorem gram9T : gramE lines9T = refG P9T Q9T c9 := by
  funext i j
  rw [refG, (tab9T_eq i j).1, (tab9T_eq i j).2]
  exact congrFun (congrFun gram10 i.succ) j.succ

theorem gram9A : gramE lines9A = refG P9A Q9A c9 := by
  funext i j
  rw [refG, (tab9A_eq i j).1, (tab9A_eq i j).2]
  exact congrFun (congrFun gram10 i.castSucc) j.castSucc

theorem isPacking9T : IsPacking lines9T c9 30 := isPacking_of_table gram9T tab9T c9_lo c9_hi (by decide +kernel) (by norm_num)

theorem isPacking9A : IsPacking lines9A c9 28 := isPacking_of_table gram9A tab9A c9_lo c9_hi (by decide +kernel) (by norm_num)

/-- the sum of the squares of a Gram matrix does not depend on the numbering and the signs -/
theorem Same.sq_sum {N : ℕ} {G G' : Fin N → Fin N → ℝ} (h : Same G G') : ∑ i, ∑ j, G' i j ^ 2 = ∑ i, ∑ j, G i j ^ 2 := by
  obtain ⟨σ, ε, hε, rfl⟩ := h
  have : ∀ i j, act σ ε G i j ^ 2 = G (σ i) (σ j) ^ 2 := fun i j => by
    have h1 := hε.mul_self i; have h2 := hε.mul_self j
    rw [act]; linear_combination (ε j * ε j * G (σ i) (σ j) ^ 2) * h1 + G (σ i) (σ j) ^ 2 * h2
  simp only [this]
  rw [Equiv.sum_comp σ fun i => ∑ j, G i (σ j) ^ 2]
  exact sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => G i j ^ 2

/-- **The two packings of nine lines are not congruent.** -/
theorem not_congruent9 : ¬ Congruent lines9T lines9A := by
  intro h
  have := (congruent_iff.1 h).sq_sum
  rw [gram9T, gram9A] at this
  simp [refG, Fin.sum_univ_succ, P9T, Q9T, P9A, Q9A] at this
  have e := c9_eq; have b := c9_bd
  nlinarith

end LinesR4
