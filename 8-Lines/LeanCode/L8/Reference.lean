import LinesR4.Congruence
import L8.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Eight lines: the inner products of the best configuration

The Gram matrix of `lines8` is given by integer tables (`gram8`), and 24 pairs of lines are at the least angle (`isPacking8`). The cosine `c8` is the positive solution of `c² + 2 c = 1`.
-/

namespace LinesR4
open Finset
open scoped RealInnerProductSpace

/-- signs of the 24 contacts of `lines8`, `0` at the other pairs -/
def S8 : Fin 8 → Fin 8 → ℤ := ![![0, 0, 1, 1, 1, -1, -1, -1], ![0, 0, 1, 1, -1, 1, -1, -1], ![1, 1, 0, 0, 1, 1, 1, -1], ![1, 1, 0, 0, 1, 1, -1, 1], ![1, -1, 1, 1, 0, 0, 1, 1], ![-1, 1, 1, 1, 0, 0, 1, 1], ![-1, -1, 1, -1, 1, 1, 0, 0], ![-1, -1, -1, 1, 1, 1, 0, 0]]

/-- `G8 i j = P8 i j / 3 + Q8 i j * c` -/
def P8 : Fin 8 → Fin 8 → ℤ := ![![3, 3, 0, 0, 0, 0, 0, 0], ![3, 3, 0, 0, 0, 0, 0, 0], ![0, 0, 3, 3, 0, 0, 0, 0], ![0, 0, 3, 3, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 3, 0, 0], ![0, 0, 0, 0, 3, 3, 0, 0], ![0, 0, 0, 0, 0, 0, 3, 3], ![0, 0, 0, 0, 0, 0, 3, 3]]

@[inherit_doc P8] def Q8 : Fin 8 → Fin 8 → ℤ := ![![0, -2, 1, 1, 1, -1, -1, -1], ![-2, 0, 1, 1, -1, 1, -1, -1], ![1, 1, 0, -2, 1, 1, 1, -1], ![1, 1, -2, 0, 1, 1, -1, 1], ![1, -1, 1, 1, 0, -2, 1, 1], ![-1, 1, 1, 1, -2, 0, 1, 1], ![-1, -1, 1, -1, 1, 1, 0, -2], ![-1, -1, -1, 1, 1, 1, -2, 0]]

theorem tab8 : TabOk S8 P8 Q8 := by decide +kernel

theorem c8_eq : c8 ^ 2 + 2 * c8 = 1 := by have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); unfold c8; linear_combination this

theorem c8_bd : 0.414 < c8 ∧ c8 < 0.415 := by
  have h1 : 1.414 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √2 < 1.415 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold c8; constructor <;> linarith

theorem c8_pos : 0 < c8 := by linarith [c8_bd.1]

/-- `lines8` with free numbers -/
def mk8 (a d b : ℝ) : Fin 8 → E4 :=
  ![!₂[a, 0, b, 0], !₂[a, 0, -b, 0], !₂[d, d, 0, b], !₂[d, d, 0, -b], !₂[0, a, b, 0], !₂[0, a, -b, 0], !₂[-d, d, 0, b], !₂[-d, d, 0, -b]]

theorem mk8_gram {a d b c : ℝ} (ha : a * a = 1 - c) (hd : d * d = (1 - c) / 2) (had : a * d = c) (hb : b * b = c) (i j : Fin 8) :
    ⟪mk8 a d b i, mk8 a d b j⟫ = P8 i j / 3 + Q8 i j * c := by
  rw [inner_sum4, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [mk8, P8, Q8] <;> linarith

theorem gram8 : gramE lines8 = refG P8 Q8 c8 := by
  funext i j
  have s2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have b := c8_bd
  have p2 : √2 ≠ 0 := by have : c8 = √2 - 1 := rfl; intro h; linarith
  have a2 : √(2 - √2) * √(2 - √2) = 2 - √2 := Real.mul_self_sqrt (by have : c8 = √2 - 1 := rfl; linarith)
  refine mk8_gram (a := √(2 - √2)) (d := √(2 - √2) / √2) (b := √c8) ?_ ?_ ?_ (Real.mul_self_sqrt (by linarith)) i j
  · rw [a2]; unfold c8; ring
  · rw [div_mul_div_comm, a2, s2]; unfold c8; ring
  · rw [mul_div_assoc', a2, div_eq_iff p2]; unfold c8; linarith

theorem isPacking8 : IsPacking lines8 c8 24 :=
  isPacking_of_table gram8 tab8 (by linarith [c8_bd.1]) (by linarith [c8_bd.2]) (by decide +kernel) (by norm_num)

end LinesR4
