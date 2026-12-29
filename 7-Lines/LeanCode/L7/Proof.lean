import L7.Search
import L7.Trees
import L7.Contact
import LinesR4.TreeSound

/-!
# Seven lines: the end of the proof

The box trees exclude every sign class outside of the contact neighbourhoods (`trees7`), and the search and the contact test give the theorem `optimal7 : Lines7`.
-/

namespace LinesR4

theorem trees7 {c : ℝ} (h0 : 0 < c) (h : 4 * c ^ 2 + c = 1) : Trees7 c := fun k hk _ hG hs hr => by
  obtain ⟨t, ht⟩ := Tree.done7 k hk
  exact Tree.no_code (N := 7) (f := 8) (g := 2) (A := 167873) (by decide +kernel) ht ((scale7 h0 h).trans (by norm_num)) hG hs hr

theorem lines7_of (u : Unique c7 fun _ : Unit => refG P7 Q7 c7) : Lines7 :=
  ⟨isPacking7, fun Y hY => by simpa using optimal_of_unique (fun _ => gram7) (fun _ => isPacking7) u Y hY⟩

theorem lines7_from {τ : ℝ} (s : ∀ c, 0 < c → 4 * c ^ 2 + c = 1 → NoOther c (fun _ : Unit => S7) fun _ => τ)
    (n : ∀ c, 0 < c → 4 * c ^ 2 + c = 1 → Near c (refG P7 Q7 c) S7 τ) : Lines7 :=
  lines7_of (unique_of (s _ c7_pos c7_eq) fun _ => n _ c7_pos c7_eq)

/-- **The optimal packing of 7 lines in `ℝ⁴`**; the statement `Lines7` is explained in `L7.Statement`. -/
theorem optimal7 : Lines7 := lines7_from (τ := 1 / 20) (fun _ h0 h => search7 h0 h (trees7 h0 h)) near7

end LinesR4
