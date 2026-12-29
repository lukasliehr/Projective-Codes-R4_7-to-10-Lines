import LinesR4.SearchRows
import LinesR4.SignsChecker
import CAP.Core.Packed

/-!
# The search from its certificates

`noOther_of_trees`: the classes of the sign patterns cover everything, and the box trees with their additional rows exclude every class outside of the contact neighbourhoods. The rows
are stored as packed numbers, and a finite check compares them with the rows that are justified in `LinesR4.SearchRows` (`RowFits`).
-/

namespace LinesR4
open Finset

variable {N : ℕ} {c : ℝ}

/-- the sign pattern with the negative signs at the bits of `neg` (pairs `i < j` in lexicographic order) -/
def pat (N neg : ℕ) (i j : Fin N) : Bool := neg.testBit (Signs.edge N (min i.val j.val) (max i.val j.val))

theorem rep_eq {n masks k neg : ℕ} (h : Signs.entry n masks k = neg) : Signs.rep n masks k = pat n neg := by subst h; rfl

/-- entry of a packed row at the pair `i < j` -/
def rowE (N : ℕ) (r : ℕ × ℕ) (i j : Fin N) : ℤ := (CAP.slot 64 r.1 (Signs.edge N i j) : ℤ) - 1

/-- the pair in increasing order -/
def ord2 (i j : Fin N) : Fin N × Fin N := if i < j then (i, j) else (j, i)

/-- `r` is the row of the contact neighbourhood `m`; `τ = tn / td`; scale `M`, `a = A / M` -/
def ConFits {ι : Type} (S : ι → Fin N → Fin N → ℤ) (tn td : ι → ℕ) (A M : ℕ) (s : Fin N → Fin N → Bool) (r : ℕ × ℕ) (m : ι × (Fin N → Fin N) × (Fin N → Bool)) : Prop :=
  (∀ i j, i < j → rowE N r i j = |relS m.2.1 m.2.2 (S m.1) i j|) ∧ ConOk s (relS m.2.1 m.2.2 (S m.1)) (∑ i, ∑ j, if i < j then |relS m.2.1 m.2.2 (S m.1) i j| else 0) ∧
    (td m.1 : ℤ) * M * (∑ i, ∑ j, if i < j then |relS m.2.1 m.2.2 (S m.1) i j| else 0) ≤ td m.1 * r.2 + A * tn m.1

instance {ι : Type} (S : ι → Fin N → Fin N → ℤ) (tn td : ι → ℕ) (A M : ℕ) (s : Fin N → Fin N → Bool) (r : ℕ × ℕ) (m) : Decidable (ConFits S tn td A M s r m) := by
  unfold ConFits; infer_instance

/-- `r` is the ordering row at the pair `e` with the symmetry `w` -/
def OrdFits (r : ℕ × ℕ) (w : OrdRow N) (e : Fin N × Fin N) : Prop :=
  e.1 < e.2 ∧ (ord2 (w.q e.1) (w.q e.2)).1 < (ord2 (w.q e.1) (w.q e.2)).2 ∧
    ∀ i j, i < j → rowE N r i j = (if i = e.1 ∧ j = e.2 then 1 else 0) - if i = (ord2 (w.q e.1) (w.q e.2)).1 ∧ j = (ord2 (w.q e.1) (w.q e.2)).2 then 1 else 0

instance (r : ℕ × ℕ) (w : OrdRow N) (e : Fin N × Fin N) : Decidable (OrdFits r w e) := by unfold OrdFits; infer_instance

/-- every packed row comes from a contact neighbourhood or from an ordering row of the class -/
def RowFits {ι : Type} (S : ι → Fin N → Fin N → ℤ) (tn td : ι → ℕ) (A M : ℕ) (C : Cls N ι) (r : ℕ × ℕ) : Prop :=
  (∃ m ∈ C.ms, ConFits S tn td A M C.s r m) ∨ ∃ w ∈ C.ws, ∃ e ∈ C.es[w.n]?.toList, OrdFits r w e

instance {ι : Type} (S : ι → Fin N → Fin N → ℤ) (tn td : ι → ℕ) (A M : ℕ) (C : Cls N ι) (r : ℕ × ℕ) : Decidable (RowFits S tn td A M C r) := by
  unfold RowFits; infer_instance

/-- the packed row holds for `G` -/
def RowHolds (N : ℕ) (A : ℕ) (r : ℕ × ℕ) (G : Fin N → Fin N → ℝ) : Prop := (∑ i, ∑ j, if i < j then (rowE N r i j : ℝ) * |G i j| else 0) * A ≤ r.2

theorem row_congr {r : ℕ × ℕ} {h : Fin N → Fin N → ℤ} (e : ∀ i j, i < j → rowE N r i j = h i j) (G : Fin N → Fin N → ℝ) :
    (∑ i, ∑ j, if i < j then (rowE N r i j : ℝ) * |G i j| else 0) = rowSum h G :=
  sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs with g; exacts [by rw [e i j g], rfl]

theorem pair_sum {e : Fin N × Fin N} (he : e.1 < e.2) (G : Fin N → Fin N → ℝ) : (∑ i, ∑ j, if i < j then ((if i = e.1 ∧ j = e.2 then 1 else 0 : ℤ) : ℝ) * |G i j| else 0) = |G e.1 e.2| := by
  rw [sum_eq_single e.1, sum_eq_single e.2]
  · simp [he]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (mem_univ _) h
  · intro i _ hi; exact sum_eq_zero fun j _ => by simp [hi]
  · intro h; exact absurd (mem_univ _) h

theorem abs_ord2 {G : Fin N → Fin N → ℝ} (hG : Code N c G) (i j : Fin N) : |G (ord2 i j).1 (ord2 i j).2| = |G i j| := by
  unfold ord2; split_ifs; exacts [rfl, by rw [hG.symm]]

theorem rows_hold {ι : Type} {S : ι → Fin N → Fin N → ℤ} {tn td : ι → ℕ} {A M : ℕ} (hA : (A : ℝ) * c ≤ M) (htd : ∀ r, 0 < td r) {C : Cls N ι} {rows : List (ℕ × ℕ)}
    (fits : ∀ r ∈ rows, RowFits S tn td A M C r) {G : Fin N → Fin N → ℝ} (hG : Code N c G) (hs : Pat C.s G)
    (hm : ∀ m ∈ C.ms, 2 * ((tn m.1 : ℝ) / td m.1) < gap2 c (relS m.2.1 m.2.2 (S m.1)) G) (hw : ∀ w ∈ C.ws, w.Holds C.es G) : ∀ r ∈ rows, RowHolds N A r G := by
  intro r hr
  rcases fits r hr with ⟨m, m1, h1, h2, h3⟩ | ⟨w, w1, e, e1, h1, h2, h3⟩
  · rw [RowHolds, row_congr h1]
    exact contact_row' hG hs h2 hA (htd m.1) h3 (hm m m1)
  · rw [RowHolds, row_congr h3, rowSum]
    have k := hw w w1 e (by simpa using e1)
    have : ∀ i j : Fin N, (if i < j then (((if i = e.1 ∧ j = e.2 then 1 else 0) - if i = (ord2 (w.q e.1) (w.q e.2)).1 ∧ j = (ord2 (w.q e.1) (w.q e.2)).2 then 1 else 0 : ℤ) : ℝ) * |G i j| else 0) =
        (if i < j then ((if i = e.1 ∧ j = e.2 then 1 else 0 : ℤ) : ℝ) * |G i j| else 0) -
          if i < j then ((if i = (ord2 (w.q e.1) (w.q e.2)).1 ∧ j = (ord2 (w.q e.1) (w.q e.2)).2 then 1 else 0 : ℤ) : ℝ) * |G i j| else 0 := fun i j => by
      by_cases g : i < j
      · rw [if_pos g, if_pos g, if_pos g, Int.cast_sub, sub_mul]
      · rw [if_neg g, if_neg g, if_neg g, sub_zero]
    simp only [this, sum_sub_distrib]
    rw [pair_sum h1, pair_sum h2, abs_ord2 hG]
    have : (|G e.1 e.2| - |G (w.q e.1) (w.q e.2)|) * (A : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    exact this.trans (Nat.cast_nonneg _)

/-- **The search from its certificates**: cover of the sign patterns, box trees, justification of the rows. -/
theorem noOther_of_trees {ι : Type} {S : ι → Fin N → Fin N → ℤ} {tn td : ι → ℕ} {A M K masks : ℕ} {rowsOf : ℕ → List (ℕ × ℕ)}
    (cov : Cover N K (Signs.rep N masks)) (hA : (A : ℝ) * c ≤ M) (htd : ∀ r, 0 < td r)
    (fits : ∀ k < K, rowsOf k = [] ∨ ∃ C : Cls N ι, C.s = Signs.rep N masks k ∧ C.Ok ∧ ∀ r ∈ rowsOf k, RowFits S tn td A M C r)
    (tree : ∀ k < K, ∀ G, Code N c G → (∀ i j : Fin N, i < j → 0 ≤ (if (Signs.entry N masks k).testBit (Signs.edge N i j) then -1 else 1 : ℝ) * G i j) →
      (∀ r ∈ rowsOf k, RowHolds N A r G) → False) : NoOther c S fun r => (tn r : ℝ) / td r := by
  have sgn : ∀ k (G : Fin N → Fin N → ℝ), Pat (Signs.rep N masks k) G →
      ∀ i j : Fin N, i < j → 0 ≤ (if (Signs.entry N masks k).testBit (Signs.edge N i j) then -1 else 1 : ℝ) * G i j := fun k G h i j hij => by
    have := h i j hij.ne
    rw [Signs.rep, min_eq_left (Fin.lt_def.1 hij).le, max_eq_right (Fin.lt_def.1 hij).le] at this
    revert this; cases (Signs.entry N masks k).testBit (Signs.edge N i j) <;> exact id
  refine noOther_of cov fun k hk => ?_
  rcases fits k hk with h | ⟨C, h1, h2, h3⟩
  · exact excl_plain fun G hG hs => tree k hk G hG (sgn k G hs) (by rw [h]; simp)
  · exact ⟨C, h1, h2, fun G hG hs hm hw => tree k hk G hG (sgn k G (h1 ▸ hs)) (rows_hold hA htd h3 hG hs hm hw)⟩

end LinesR4
