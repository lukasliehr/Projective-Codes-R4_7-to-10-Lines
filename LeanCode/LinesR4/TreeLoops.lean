import LinesR4.TreePack
import LinesR4.TreeLeaf
import LinesR4.SignsChecker
import LinesR4.TreeInduction
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sum

/-!
# The loops of the checker as sums

The values that the checker for the box trees computes are written as sums over the pairs of lines, and the numbering of these pairs is related to `Fin N × Fin N`.
-/

namespace LinesR4.Tree
open CAP Finset

theorem diaK_eq (P : Par) (mW t zc zd : ℕ) : ∀ l : List ℕ, diaK P mW t zc zd l =
    ∑ k ∈ range l.length, diaE P t (Nat.land (Nat.shiftRight zc (l.getD k 0)) mW) (Nat.land (Nat.shiftRight zd (l.getD k 0)) mW)
  | [] => rfl
  | n :: l => by rw [List.length_cons, sum_range_succ', add_comm, show diaK P mW t zc zd (n :: l) = _ + diaK P mW t zc zd l from rfl, diaK_eq P mW t zc zd l]; rfl

/-- the term of the edge `k` with bit position `n` -/
def edT (P : Par) (ys mW zc zd sg box L n k : ℕ) : ℕ :=
  if sg.testBit k then edgE P ys (Nat.land (Nat.shiftRight zc n) mW) (Nat.land (Nat.shiftRight zc n) mW) (Nat.land (Nat.shiftRight zd n) mW) (loB box k) (hiB box k) (slot 64 L k)
  else edgE P ys (Nat.land (Nat.shiftRight zc n) mW) (Nat.land (Nat.shiftRight zd n) mW) (Nat.land (Nat.shiftRight zc n) mW) (loB box k) (hiB box k) (slot 64 L k)

theorem loB_succ (box k : ℕ) : loB (Nat.shiftRight box 16) k = loB box (k + 1) := by
  show Nat.land ((box >>> 16) >>> (16 * k)) 255 = Nat.land (box >>> (16 * (k + 1))) 255
  rw [← Nat.shiftRight_add, show 16 + 16 * k = 16 * (k + 1) by ring]

theorem hiB_succ (box k : ℕ) : hiB (Nat.shiftRight box 16) k = hiB box (k + 1) := by
  show Nat.land ((box >>> 16) >>> (16 * k + 8)) 255 = Nat.land (box >>> (16 * (k + 1) + 8)) 255
  rw [← Nat.shiftRight_add, show 16 + (16 * k + 8) = 16 * (k + 1) + 8 by ring]

theorem slot64_succ (L k : ℕ) : slot 64 (Nat.shiftRight L 64) k = slot 64 L (k + 1) := Lanes.slot_shr 64 L 1 k

theorem edT_succ (P : Par) (ys mW zc zd sg box L n k : ℕ) :
    edT P ys mW zc zd (Nat.shiftRight sg 1) (Nat.shiftRight box 16) (Nat.shiftRight L 64) n k = edT P ys mW zc zd sg box L n (k + 1) := by
  have h : (Nat.shiftRight sg 1).testBit k = sg.testBit (k + 1) := by rw [add_comm]; exact Nat.testBit_shiftRight sg
  simp only [edT, loB_succ, hiB_succ, slot64_succ, h]

theorem edgK_cons (P : Par) (ys mW zc zd n : ℕ) (l : List ℕ) (sg box L : ℕ) : edgK P ys mW zc zd (n :: l) sg box L =
    edT P ys mW zc zd sg box L n 0 + edgK P ys mW zc zd l (Nat.shiftRight sg 1) (Nat.shiftRight box 16) (Nat.shiftRight L 64) := by
  have h1 : Nat.beq (Nat.land sg 1) 1 = sg.testBit 0 := by
    rw [Nat.testBit_zero, show Nat.land sg 1 = sg % 2 from Nat.and_one_is_mod sg]
    rcases Nat.mod_two_eq_zero_or_one sg with h | h <;> rw [h] <;> rfl
  have h2 : Nat.land box 255 = loB box 0 := rfl
  have h3 : Nat.land (Nat.shiftRight box 8) 255 = hiB box 0 := rfl
  have h4 : Nat.land L 18446744073709551615 = slot 64 L 0 := by
    rw [slot_eq, show Nat.land L 18446744073709551615 = L % 2 ^ 64 from Nat.and_two_pow_sub_one_eq_mod L 64]; norm_num
  have h : edgK P ys mW zc zd (n :: l) sg box L = Bool.rec (motive := fun _ => ℕ)
      (edgE P ys (Nat.land (Nat.shiftRight zc n) mW) (Nat.land (Nat.shiftRight zd n) mW) (Nat.land (Nat.shiftRight zc n) mW) (Nat.land box 255) (Nat.land (Nat.shiftRight box 8) 255) (Nat.land L 18446744073709551615))
      (edgE P ys (Nat.land (Nat.shiftRight zc n) mW) (Nat.land (Nat.shiftRight zc n) mW) (Nat.land (Nat.shiftRight zd n) mW) (Nat.land box 255) (Nat.land (Nat.shiftRight box 8) 255) (Nat.land L 18446744073709551615))
      (Nat.beq (Nat.land sg 1) 1) + edgK P ys mW zc zd l (Nat.shiftRight sg 1) (Nat.shiftRight box 16) (Nat.shiftRight L 64) := rfl
  rw [h, h1, h2, h3, h4, edT]
  congr 1
  cases sg.testBit 0 <;> rfl

theorem edgK_eq (P : Par) (ys mW zc zd : ℕ) : ∀ (l : List ℕ) (sg box L : ℕ), edgK P ys mW zc zd l sg box L = ∑ k ∈ range l.length, edT P ys mW zc zd sg box L (l.getD k 0) k
  | [], _, _, _ => rfl
  | n :: l, sg, box, L => by
    rw [edgK_cons, edgK_eq P ys mW zc zd l, List.length_cons, sum_range_succ', add_comm]
    congr 1; exact sum_congr rfl fun k _ => edT_succ ..

theorem rowK_eq (z : ℕ) (F : ℕ → ℕ → ℕ → ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (off L b Y : ℕ), ∃ y : ℕ → ℕ, (∀ k, y k < 2 ^ 48) ∧
    rowK z F l off L b Y = F (off + 48 * l.length) (L + ∑ k ∈ range l.length, y k * (l.getD k (0, 0)).1) (b + ∑ k ∈ range l.length, y k * (l.getD k (0, 0)).2) (Y + ∑ k ∈ range l.length, y k)
  | [], off, L, b, Y => ⟨fun _ => 0, fun _ => by norm_num, by simp; rfl⟩
  | r :: l, off, L, b, Y => by
    set y₀ := Nat.land (Nat.shiftRight z off) 281474976710655 with hy
    have lt : y₀ < 2 ^ 48 := by
      rw [hy, show Nat.land (Nat.shiftRight z off) 281474976710655 = (z >>> off) % 2 ^ 48 from Nat.and_two_pow_sub_one_eq_mod _ 48]; exact Nat.mod_lt _ (by norm_num)
    obtain ⟨y, h, e⟩ := rowK_eq z F l (off + 48) (L + y₀ * r.1) (b + y₀ * r.2) (Y + y₀)
    refine ⟨fun k => Nat.casesOn k y₀ y, fun k => by cases k <;> [exact lt; exact h _], ?_⟩
    refine Eq.trans (show _ = rowK z F l (off + 48) (L + y₀ * r.1) (b + y₀ * r.2) (Y + y₀) from rfl) (e.trans ?_)
    simp only [List.length_cons, sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
    show F _ _ _ _ = F _ (L + (_ + y₀ * r.1)) (b + (_ + y₀ * r.2)) (Y + (_ + y₀))
    congr 1 <;> ring

/-- the packed `∑ y (h + 1)` -/
theorem slot_rows {E : ℕ} {rows : List (ℕ × ℕ)} (ok : rowsOk E rows = true) {y : ℕ → ℕ} (hy : ∀ k, y k < 2 ^ 48) {e : ℕ} (he : e < E) :
    slot 64 (∑ k ∈ range rows.length, y k * (rows.getD k (0, 0)).1) e = ∑ k ∈ range rows.length, y k * slot 64 (rows.getD k (0, 0)).1 e := by
  rw [rowsOk, Bool.and_eq_true, List.all_eq_true] at ok
  have hl : rows.length ≤ 1024 := Nat.le_of_ble_eq_true ok.1
  have hr : ∀ k ∈ range rows.length, ∃ ρ : ℕ → ℕ, (∀ i, i < E → ρ i ≤ 3) ∧ (rows.getD k (0, 0)).1 = packSum 64 E ρ := fun k hk => by
    have hk := mem_range.1 hk
    have h := ok.2 (rows.getD k (0, 0)) (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)
    obtain ⟨ρ, h1, h2⟩ := row_spec (N := E) (W := 64) (by norm_num) (B := 3) (by norm_num) (rows.getD k (0, 0)).1
    exact ⟨ρ, h1, (Nat.eq_of_beq_eq_true h).symm.trans h2⟩
  choose! ρ h1 h2 using hr
  have e1 : ∑ k ∈ range rows.length, y k * (rows.getD k (0, 0)).1 = packSum 64 E fun e => ∑ k ∈ range rows.length, y k * ρ k e := by
    rw [packSum_sum]; exact sum_congr rfl fun k hk => by rw [h2 k hk, packSum_mul]
  have e2 : ∀ k ∈ range rows.length, ∀ e < E, slot 64 (rows.getD k (0, 0)).1 e = ρ k e := fun k hk e he => by
    rw [h2 k hk]; exact slot_packSum _ _ _ (fun i hi => (h1 k hk i hi).trans_lt (by norm_num)) e he
  rw [e1, slot_packSum _ _ _ (fun e he => ?_) e he]
  · exact sum_congr rfl fun k hk => by rw [e2 k hk e he]
  · calc ∑ k ∈ range rows.length, y k * ρ k e ≤ ∑ _k ∈ range rows.length, 2 ^ 48 * 3 := sum_le_sum fun k hk => Nat.mul_le_mul (hy k).le (h1 k hk e he)
      _ = rows.length * (2 ^ 48 * 3) := by rw [sum_const, card_range, smul_eq_mul]
      _ ≤ 1024 * (2 ^ 48 * 3) := Nat.mul_le_mul_right _ hl
      _ < 2 ^ 64 := by norm_num

/-! ## The numbering of the edges -/

/-- the pairs `i < j` in the order of the edges -/
def prs (N : ℕ) : List (ℕ × ℕ) := (List.range N).flatMap fun i => ((List.range N).filter (i < ·)).map fun j => (i, j)

/-- the facts about the numbering, a finite check for each `N` -/
def EdgeOk (N : ℕ) : Prop :=
  (∀ i j : Fin N, i < j → Signs.edge N i j < (prs N).length ∧ (prs N).getD (Signs.edge N i j) (0, 0) = (i.val, j.val)) ∧
  ∀ k < (prs N).length, ((prs N).getD k (0, 0)).1 < ((prs N).getD k (0, 0)).2 ∧ ((prs N).getD k (0, 0)).2 < N ∧ Signs.edge N ((prs N).getD k (0, 0)).1 ((prs N).getD k (0, 0)).2 = k

instance (N : ℕ) : Decidable (EdgeOk N) := by unfold EdgeOk; infer_instance

theorem edgeOk {N : ℕ} (h : N = 7 ∨ N = 8 ∨ N = 9) : EdgeOk N := by rcases h with rfl | rfl | rfl <;> decide +kernel

theorem sum_edges {N : ℕ} (h : EdgeOk N) (F : ℕ → ℝ) : ∑ k ∈ range (prs N).length, F k = ∑ i : Fin N, ∑ j : Fin N, if i < j then F (Signs.edge N i j) else 0 := by
  rw [← sum_product', ← sum_filter (fun p : Fin N × Fin N => p.1 < p.2) fun p => F (Signs.edge N p.1 p.2)]
  symm
  refine sum_bij (fun p _ => Signs.edge N p.1 p.2) (fun p hp => mem_range.2 (h.1 _ _ (mem_filter.1 hp).2).1) (fun p hp q hq e => ?_) (fun k hk => ?_) fun _ _ => rfl
  · have h1 := (h.1 _ _ (mem_filter.1 hp).2).2; have h2 := (h.1 _ _ (mem_filter.1 hq).2).2
    rw [e, h2] at h1
    exact (Prod.ext (Fin.ext (congrArg Prod.fst h1)) (Fin.ext (congrArg Prod.snd h1))).symm
  · obtain ⟨a, b, c⟩ := h.2 k (mem_range.1 hk)
    exact ⟨(⟨_, a.trans b⟩, ⟨_, b⟩), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, a⟩, c⟩

end LinesR4.Tree
