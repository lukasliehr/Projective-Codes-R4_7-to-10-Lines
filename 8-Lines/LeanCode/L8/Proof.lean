import L8.Search
import L8.Trees
import L8.Contact
import LinesR4.TreeSound

/-!
# Eight lines: the end of the proof

The box trees exclude every sign class outside of the contact neighbourhoods (`trees8`), and the search and the contact test give the theorem `optimal8 : Lines8`.
-/

namespace LinesR4

theorem trees8 {c : ℝ} (h0 : 0 < c) (h : c ^ 2 + 2 * c = 1) : Trees8 c := fun k hk _ hG hs hr => by
  obtain ⟨t, ht⟩ := Tree.done8 k hk
  exact Tree.no_code (N := 8) (f := 12) (g := 1) (A := 40503782) (by decide +kernel) ht ((scale8 h0 h).trans (by norm_num)) hG hs hr

theorem lines8_of (u : Unique c8 fun _ : Unit => refG P8 Q8 c8) : Lines8 :=
  ⟨isPacking8, fun Y hY => by simpa using optimal_of_unique (fun _ => gram8) (fun _ => isPacking8) u Y hY⟩

theorem lines8_from {τ : ℝ} (s : ∀ c, 0 < c → c ^ 2 + 2 * c = 1 → NoOther c (fun _ : Unit => S8) fun _ => τ)
    (n : ∀ c, 0 < c → c ^ 2 + 2 * c = 1 → Near c (refG P8 Q8 c) S8 τ) : Lines8 :=
  lines8_of (unique_of (s _ c8_pos c8_eq) fun _ => n _ c8_pos c8_eq)

/-- **The optimal packing of 8 lines in `ℝ⁴`**; the statement `Lines8` is explained in `L8.Statement`. -/
theorem optimal8 : Lines8 := lines8_from (τ := 237 / 1000) (fun _ h0 h => search8 h0 h (trees8 h0 h)) near8

end LinesR4
