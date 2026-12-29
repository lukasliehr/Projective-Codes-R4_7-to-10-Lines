import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# A quadratic form on symmetric arrays, written over the pairs `p < q`

The pairs are enumerated by `P e < Q e`.
-/

namespace LinesR4
open Finset

theorem sum_lt_pairs {n h : ℕ} {P Q : Fin h → Fin n} (hlt : ∀ e, P e < Q e) (hinj : ∀ e f, P e = P f → Q e = Q f → e = f) (hsur : ∀ p q, p < q → ∃ e, P e = p ∧ Q e = q)
    (g : Fin n → Fin n → ℝ) : (∑ p, ∑ q, if p < q then g p q else 0) = ∑ e, g (P e) (Q e) := by
  rw [← sum_product' univ univ fun p q => if p < q then g p q else 0, ← sum_filter fun x : Fin n × Fin n => x.1 < x.2]
  symm
  refine sum_nbij (fun e => (P e, Q e)) (fun e _ => by simp [hlt]) (fun e _ f _ he => hinj e f (congrArg Prod.fst he) (congrArg Prod.snd he)) ?_ fun _ _ => rfl
  rintro ⟨p, q⟩ hpq
  obtain ⟨e, h1, h2⟩ := hsur p q (by simpa using hpq)
  exact ⟨e, by simp, by simp [h1, h2]⟩

theorem sum_all_pairs {n h : ℕ} {P Q : Fin h → Fin n} (hlt : ∀ e, P e < Q e) (hinj : ∀ e f, P e = P f → Q e = Q f → e = f) (hsur : ∀ p q, p < q → ∃ e, P e = p ∧ Q e = q)
    (g : Fin n → Fin n → ℝ) (h0 : ∀ p, g p p = 0) : ∑ p, ∑ q, g p q = ∑ e, (g (P e) (Q e) + g (Q e) (P e)) := by
  have e : ∀ p q, g p q = (if p < q then g p q else 0) + if q < p then g p q else 0 := fun p q => by
    rcases lt_trichotomy p q with h | h | h
    · rw [if_pos h, if_neg h.not_gt, add_zero]
    · subst h; simp [h0]
    · rw [if_neg h.not_gt, if_pos h, zero_add]
  rw [sum_congr rfl fun p _ => sum_congr rfl fun q _ => e p q]
  simp only [sum_add_distrib]
  rw [sum_lt_pairs hlt hinj hsur, sum_comm, sum_lt_pairs hlt hinj hsur fun q p => g p q]

theorem form_pairs {n h : ℕ} (P Q : Fin h → Fin n) (hlt : ∀ e, P e < Q e) (hinj : ∀ e f, P e = P f → Q e = Q f → e = f) (hsur : ∀ p q, p < q → ∃ e, P e = p ∧ Q e = q)
    (κ : Fin n → Fin n → Fin n → Fin n → ℝ) (Δ : Fin n → Fin n → ℝ) (hs : ∀ p q, Δ p q = Δ q p) (h0 : ∀ p, Δ p p = 0) :
    ∑ p, ∑ q, ∑ r, ∑ s, κ p q r s * (Δ p q * Δ r s)
      = ∑ e, ∑ f, (κ (P e) (Q e) (P f) (Q f) + κ (Q e) (P e) (P f) (Q f) + κ (P e) (Q e) (Q f) (P f) + κ (Q e) (P e) (Q f) (P f)) * (Δ (P e) (Q e) * Δ (P f) (Q f)) := by
  rw [sum_all_pairs hlt hinj hsur _ fun p => by simp [h0]]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_all_pairs hlt hinj hsur _ fun r => by simp [h0], sum_all_pairs hlt hinj hsur _ fun r => by simp [h0], ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [hs (Q e) (P e), hs (Q f) (P f)]; ring

end LinesR4
