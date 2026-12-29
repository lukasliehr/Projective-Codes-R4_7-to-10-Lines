import L9.Search
import L9.Trees
import L9.Contact
import LinesR4.TreeSound

/-!
# Nine lines: the end of the proof

The box trees exclude every sign class outside of the contact neighbourhoods (`trees9`), and the search and the contact test give the theorem `optimal9 : Lines9`.
-/

namespace LinesR4

theorem trees9 {c : ℝ} (h0 : 0 < c) (h : 3 * c ^ 2 + c = 1) : Trees9 c := fun k hk _ hG hs hr => by
  obtain ⟨t, ht⟩ := Tree.done9 k hk
  exact Tree.no_code (N := 9) (f := 12) (g := 3) (A := 38634164) (by decide +kernel) ht ((scale9 h0 h).trans (by norm_num)) hG hs hr

theorem lines9_of (u : Unique c9 fun r => refG (P9 r) (Q9 r) c9) : Lines9 := by
  refine ⟨isPacking9T, isPacking9A, not_congruent9, fun Y hY => ?_⟩
  have := optimal_of_unique (X := fun r : Bool => cond r lines9A lines9T) (k := fun r => cond r 28 30)
    (fun r => by cases r; exacts [gram9T, gram9A]) (fun r => by cases r; exacts [isPacking9T, isPacking9A]) u Y hY
  simpa [Bool.exists_bool] using this

theorem lines9_from {τ : Bool → ℝ} (s : ∀ c, 0 < c → 3 * c ^ 2 + c = 1 → NoOther c S9 τ)
    (n : ∀ c, 0 < c → 3 * c ^ 2 + c = 1 → ∀ r, Near c (refG (P9 r) (Q9 r) c) (S9 r) (τ r)) : Lines9 :=
  lines9_of (unique_of (s _ c9_pos c9_eq) (n _ c9_pos c9_eq))

/-- **The two optimal packings of 9 lines in `ℝ⁴`**; the statement `Lines9` is explained in `L9.Statement`. -/
theorem optimal9 : Lines9 := lines9_from (τ := fun r => cond r (4 / 25) (8 / 25)) (fun _ h0 h => search9 h0 h (trees9 h0 h)) near9

end LinesR4
