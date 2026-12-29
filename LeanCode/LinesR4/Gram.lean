import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Gram matrices of lines

The proofs treat `N` lines through their Gram matrix `G i j = ⟪X i, X j⟫` only. `Code N c G` says that `G` is the Gram matrix of `N` unit vectors of `ℝ⁴` whose inner products
lie between `-c` and `c`. Two such matrices describe the same lines if they differ by a permutation of the indices and by the signs of the vectors (`Same`).

The proof for each number of lines has two parts. The search (`NoOther`) shows that every such matrix is, up to numbering and signs, close to that of the best configuration, and the
contact test (`Near`) shows that a matrix that is close to it is equal to it. Together they give the uniqueness (`Unique`, `unique_of`).
-/

namespace LinesR4
open Finset

variable {N : ℕ}

/-- `G` is the Gram matrix of `N` unit vectors of `ℝ⁴` with coherence at most `c`. -/
structure Code (N : ℕ) (c : ℝ) (G : Fin N → Fin N → ℝ) : Prop where
  rank4 : ∃ y : Fin N → Fin 4 → ℝ, ∀ i j, G i j = ∑ k, y i k * y j k
  diag : ∀ i, G i i = 1
  coh : ∀ i j, i ≠ j → |G i j| ≤ c

/-- a choice of signs -/
def IsSign (ε : Fin N → ℝ) : Prop := ∀ i, ε i = 1 ∨ ε i = -1

/-- `G` after renumbering with `σ` and switching with `ε` -/
def act (σ : Equiv.Perm (Fin N)) (ε : Fin N → ℝ) (G : Fin N → Fin N → ℝ) : Fin N → Fin N → ℝ :=
  fun i j => ε i * ε j * G (σ i) (σ j)

/-- the same lines, up to renumbering and switching -/
def Same (G G' : Fin N → Fin N → ℝ) : Prop := ∃ σ ε, IsSign ε ∧ G' = act σ ε G

/-- Twice the sum of the contact deficits `c - S i j * G i j` over the pairs `i < j` with `S i j = ±1`. `S` is symmetric, `0` on the diagonal and at pairs that are no contacts. -/
def gap2 (c : ℝ) (S : Fin N → Fin N → ℤ) (G : Fin N → Fin N → ℝ) : ℝ := ∑ i, ∑ j, (|(S i j : ℝ)| * c - S i j * G i j)

/-- **Contact test**: a code whose deficits at the contacts `S` have sum at most `τ` is the reference `G₀`. -/
def Near (c : ℝ) (G₀ : Fin N → Fin N → ℝ) (S : Fin N → Fin N → ℤ) (τ : ℝ) : Prop :=
  ∀ G, Code N c G → gap2 c S G ≤ 2 * τ → G = G₀

/-- **Search**: every code is, after renumbering and switching, in one of the contact neighbourhoods `(S r, τ r)`. -/
def NoOther {ι : Type} (c : ℝ) (S : ι → Fin N → Fin N → ℤ) (τ : ι → ℝ) : Prop :=
  ∀ G, Code N c G → ∃ G' r, Same G G' ∧ gap2 c (S r) G' ≤ 2 * τ r

/-- every code is one of the references, up to renumbering and switching -/
def Unique {ι : Type} (c : ℝ) (G₀ : ι → Fin N → Fin N → ℝ) : Prop := ∀ G, Code N c G → ∃ r, Same G (G₀ r)

theorem IsSign.mul_self {ε : Fin N → ℝ} (h : IsSign ε) (i : Fin N) : ε i * ε i = 1 := by rcases h i with h | h <;> rw [h] <;> norm_num

theorem IsSign.abs {ε : Fin N → ℝ} (h : IsSign ε) (i : Fin N) : |ε i| = 1 := by rcases h i with h | h <;> rw [h] <;> norm_num

theorem Code.symm {c : ℝ} {G : Fin N → Fin N → ℝ} (h : Code N c G) (i j : Fin N) : G i j = G j i := by
  obtain ⟨y, hy⟩ := h.rank4
  rw [hy, hy]; exact sum_congr rfl fun k _ => mul_comm _ _

theorem Code.act {c : ℝ} {G : Fin N → Fin N → ℝ} (h : Code N c G) (σ : Equiv.Perm (Fin N)) {ε : Fin N → ℝ} (hε : IsSign ε) : Code N c (act σ ε G) where
  rank4 := by
    obtain ⟨y, hy⟩ := h.rank4
    refine ⟨fun i k => ε i * y (σ i) k, fun i j => ?_⟩
    simp only [LinesR4.act, hy, mul_sum]; exact sum_congr rfl fun k _ => by ring
  diag i := by simp only [LinesR4.act, h.diag, mul_one, hε.mul_self]
  coh i j hij := by
    simp only [LinesR4.act, abs_mul, hε.abs, one_mul]; exact h.coh _ _ fun e => hij (σ.injective e)

theorem Code.same {c : ℝ} {G G' : Fin N → Fin N → ℝ} (h : Code N c G) (e : Same G G') : Code N c G' := by
  obtain ⟨σ, ε, hε, rfl⟩ := e; exact h.act σ hε

theorem Same.refl (G : Fin N → Fin N → ℝ) : Same G G := ⟨1, fun _ => 1, fun _ => .inl rfl, by funext i j; simp [act]⟩

theorem Same.trans {G G' G'' : Fin N → Fin N → ℝ} (h : Same G G') (h' : Same G' G'') : Same G G'' := by
  obtain ⟨σ, ε, hε, rfl⟩ := h; obtain ⟨σ', ε', hε', rfl⟩ := h'
  refine ⟨σ'.trans σ, fun i => ε' i * ε (σ' i), fun i => ?_, by funext i j; simp only [act, Equiv.trans_apply]; ring⟩
  rcases hε' i with h | h <;> rcases hε (σ' i) with h' | h' <;> simp [h, h']

theorem Same.symm {G G' : Fin N → Fin N → ℝ} (h : Same G G') : Same G' G := by
  obtain ⟨σ, ε, hε, rfl⟩ := h
  refine ⟨σ.symm, fun i => ε (σ.symm i), fun i => hε _, ?_⟩
  funext i j; simp only [act, Equiv.apply_symm_apply]
  have h1 := hε.mul_self (σ.symm i); have h2 := hε.mul_self (σ.symm j)
  linear_combination (-(ε (σ.symm j) * ε (σ.symm j)) * G i j) * h1 - G i j * h2

/-- the search and the contact tests together -/
theorem unique_of {ι : Type} {c : ℝ} {S : ι → Fin N → Fin N → ℤ} {τ : ι → ℝ} {G₀ : ι → Fin N → Fin N → ℝ}
    (h : NoOther c S τ) (h' : ∀ r, Near c (G₀ r) (S r) (τ r)) : Unique c G₀ := by
  intro G hG
  obtain ⟨G', r, e, hr⟩ := h G hG
  exact ⟨r, h' r G' (hG.same e) hr ▸ e⟩

end LinesR4
