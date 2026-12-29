import LinesR4.Congruence
import L7.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Seven lines: the inner products of the best configuration

The Gram matrix of `lines7` is given by integer tables (`gram7`), and 18 pairs of lines are at the least angle (`isPacking7`). The cosine `c7` is the positive solution of `4 c² + c = 1`.
-/

namespace LinesR4
open Finset
open scoped RealInnerProductSpace

/-- signs of the 18 contacts of `lines7`, `0` at the other pairs -/
def S7 : Fin 7 → Fin 7 → ℤ := ![![0, 1, 1, 1, 1, 1, 1], ![1, 0, 1, 1, 1, -1, -1], ![1, 1, 0, 1, -1, 1, -1], ![1, 1, 1, 0, -1, -1, 1], ![1, 1, -1, -1, 0, 0, 0], ![1, -1, 1, -1, 0, 0, 0], ![1, -1, -1, 1, 0, 0, 0]]

/-- `G7 i j = P7 i j / 3 + Q7 i j * c` -/
def P7 : Fin 7 → Fin 7 → ℤ := ![![3, 0, 0, 0, 0, 0, 0], ![0, 3, 0, 0, 0, 0, 0], ![0, 0, 3, 0, 0, 0, 0], ![0, 0, 0, 3, 0, 0, 0], ![0, 0, 0, 0, 3, 0, 0], ![0, 0, 0, 0, 0, 3, 0], ![0, 0, 0, 0, 0, 0, 3]]

@[inherit_doc P7] def Q7 : Fin 7 → Fin 7 → ℤ := ![![0, 1, 1, 1, 1, 1, 1], ![1, 0, 1, 1, 1, -1, -1], ![1, 1, 0, 1, -1, 1, -1], ![1, 1, 1, 0, -1, -1, 1], ![1, 1, -1, -1, 0, 0, 0], ![1, -1, 1, -1, 0, 0, 0], ![1, -1, -1, 1, 0, 0, 0]]

theorem tab7 : TabOk S7 P7 Q7 := by decide +kernel

theorem c7_eq : 4 * c7 ^ 2 + c7 = 1 := by have := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num); unfold c7; linear_combination (1 / 16) * this

theorem c7_bd : 0.39 < c7 ∧ c7 < 0.391 := by
  have h1 : 4.12 < √17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √17 < 4.128 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold c7; constructor <;> linarith

theorem c7_pos : 0 < c7 := by linarith [c7_bd.1]

/-- `lines7` with free numbers -/
def mk7 (t h : ℝ) : Fin 7 → E4 :=
  ![!₂[t, t, t, h], !₂[t, -t, -t, h], !₂[-t, t, -t, h], !₂[-t, -t, t, h], !₂[1, 0, 0, 0], !₂[0, 1, 0, 0], !₂[0, 0, 1, 0]]

theorem mk7_gram {t h : ℝ} (e : 4 * t ^ 2 + t = 1) (hh : h * h = 1 - 3 * t ^ 2) (i j : Fin 7) : ⟪mk7 t h i, mk7 t h j⟫ = P7 i j / 3 + Q7 i j * t := by
  rw [inner_sum4, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [mk7, P7, Q7] <;> linarith

theorem gram7 : gramE lines7 = refG P7 Q7 c7 := by
  funext i j
  exact mk7_gram c7_eq (Real.mul_self_sqrt (by have := c7_bd; nlinarith)) i j

theorem isPacking7 : IsPacking lines7 c7 18 :=
  isPacking_of_table gram7 tab7 (by linarith [c7_bd.1]) (by linarith [c7_bd.2]) (by decide +kernel) (by norm_num)

end LinesR4
