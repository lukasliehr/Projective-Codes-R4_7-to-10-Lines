import LinesR4.TreeChecker
import CAP.Core.PackedLemmas
import CAP.Lanes.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Order.Ring.Abs

/-!
# The packed matrices of a leaf

`gramK_spec`: the slots of the number `gramK` are `H + ∑ r i * r j` for some rows `r` of integers, so that the checker computes with a positive semidefinite matrix.
-/

namespace LinesR4.Tree
open CAP Finset

/-- the packed matrix `f`: entry `(i, j)` in slot `i + (N + 1) j` -/
def D2 (W N : ℕ) (f : ℕ → ℕ → ℕ) : ℕ := packSum (W * (N + 1)) N fun j => packSum W N fun i => f i j

theorem slot_sub {W m x i j : ℕ} (hi : i < m) : slot W x (i + m * j) = slot W (slot (W * m) x j) i := by
  rw [slot_eq (W * m), slot_mod W _ m i hi, show W * m * j = W * (m * j) by ring, slot_div, add_comm]

theorem inner_lt {W N : ℕ} {f : ℕ → ℕ} (hf : ∀ i, i < N → f i < 2 ^ W) : packSum W N f < 2 ^ (W * (N + 1)) :=
  (packSum_lt W N f hf).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ N)))

theorem slot_D2 {W N : ℕ} {f : ℕ → ℕ → ℕ} (hf : ∀ i j, i < N → j < N → f i j < 2 ^ W) {i j : ℕ} (hi : i < N) (hj : j < N) :
    slot W (D2 W N f) (i + (N + 1) * j) = f i j := by
  rw [slot_sub (hi.trans (Nat.lt_succ_self N)), D2, slot_packSum _ _ _ (fun j hj => inner_lt fun i hi => hf i j hi hj) j hj,
    slot_packSum _ _ _ (fun i hi => hf i j hi hj) i hi]

theorem D2_congr {W N : ℕ} {f g : ℕ → ℕ → ℕ} (h : ∀ i j, i < N → j < N → f i j = g i j) : D2 W N f = D2 W N g :=
  packSum_congr _ _ fun j hj => packSum_congr _ _ fun i hi => h i j hi hj

theorem D2_add (W N : ℕ) (f g : ℕ → ℕ → ℕ) : D2 W N (fun i j => f i j + g i j) = D2 W N f + D2 W N g := by
  simp only [D2, packSum_add]

theorem D2_mul (W N c : ℕ) (f : ℕ → ℕ → ℕ) : D2 W N (fun i j => c * f i j) = c * D2 W N f := by
  simp only [D2, packSum_mul]

theorem D2_prod (W N : ℕ) (f g : ℕ → ℕ) : D2 W N (fun i j => f i * g j) = packSum W N f * packSum (W * (N + 1)) N g := by
  simp only [D2, mul_comm (f _), packSum_mul]
  simp only [mul_comm (g _), packSum_mul]

theorem D2_sub {W N : ℕ} {f g : ℕ → ℕ → ℕ} (h : ∀ i j, i < N → j < N → g i j ≤ f i j) : D2 W N f - D2 W N g = D2 W N fun i j => f i j - g i j := by
  have : D2 W N f = D2 W N (fun i j => f i j - g i j) + D2 W N g := by
    rw [← D2_add]; exact D2_congr fun i j hi hj => (Nat.sub_add_cancel (h i j hi hj)).symm
  omega

theorem ones_pos_eq {w n : ℕ} (hw : 0 < w) : ones w n = packSum w n fun _ => 1 := ones_eq w n hw

/-- a row: masked entries -/
theorem row_spec {W N B : ℕ} (hW : 0 < W) (hB : B < 2 ^ W) (X : ℕ) :
    ∃ ρ : ℕ → ℕ, (∀ i, i < N → ρ i ≤ B) ∧ Nat.land X (B * ones W N) = packSum W N ρ := by
  have hM : B * ones W N < 2 ^ (W * N) := by
    rw [ones_eq _ _ hW, ← packSum_const]; exact packSum_lt _ _ _ fun _ _ => hB
  refine ⟨slot W (Nat.land X (B * ones W N)), fun i hi => ?_, (packSum_slot W N _ (Nat.and_le_right.trans_lt hM)).symm⟩
  have h2 : slot W (B * ones W N) i = B := by
    rw [ones_eq _ _ hW, ← packSum_const]; exact slot_packSum _ _ _ (fun _ _ => hB) i hi
  rw [Lanes.slot_land, h2]; exact Nat.and_le_right

/-- the entries of a row in steps of `N + 1` slots -/
theorem spread_spec {W N : ℕ} (hW : 0 < W) (hN : 0 < N) {ρ : ℕ → ℕ} (hρ : ∀ i, i < N → ρ i < 2 ^ W) :
    Nat.land (packSum W N ρ * ones (W * N) N) ((2 ^ W - 1) * ones (W * (N + 1)) N) = packSum (W * (N + 1)) N ρ := by
  have hWN : 0 < W * N := Nat.mul_pos hW hN
  have hp := packSum_lt W N ρ hρ
  set p := packSum W N ρ with hpd
  have e1 : p * ones (W * N) N = packSum (W * N) N fun _ => p := by rw [ones_eq _ _ hWN, ← packSum_const]
  have lt : p * ones (W * N) N < 2 ^ (W * (N + 1) * N) := by
    rw [e1]; exact (packSum_lt _ _ _ fun _ _ => hp).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ N))))
  have hm : 2 ^ W - 1 < 2 ^ (W * (N + 1)) :=
    (Nat.sub_lt (Nat.two_pow_pos W) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (Nat.succ_pos N)))
  rw [ones_eq (W * (N + 1)) N (Nat.mul_pos hW (Nat.succ_pos N)), ← packSum_const]
  conv_lhs => rw [← packSum_slot (W * (N + 1)) N _ lt]
  have := packSum_and (W * (N + 1)) N (slot (W * (N + 1)) (p * ones (W * N) N)) (fun _ => 2 ^ W - 1) (fun j _ => slot_lt _ _ _) (fun _ _ => hm)
  refine Eq.trans this (packSum_congr _ _ fun j hj => ?_)
  show slot (W * (N + 1)) (p * ones (W * N) N) j &&& (2 ^ W - 1) = ρ j
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have h0 : slot (W * (N + 1)) (p * ones (W * N) N) j % 2 ^ W = slot W (p * ones (W * N) N) (0 + (N + 1) * j) := by
    rw [slot_sub (Nat.succ_pos N), slot_eq W (slot _ _ _)]; simp
  rw [h0, show 0 + (N + 1) * j = j + N * j by ring, slot_sub hj, e1, slot_packSum _ _ _ (fun _ _ => hp) j hj, hpd, slot_packSum _ _ _ hρ j hj]

/-! ## The loop over the rows -/

/-- the parameters for which the packing is proved -/
structure Fits (P : Par) (N W o H st : ℕ) : Prop where
  hN : 0 < N
  hW : 0 < W
  ho : 0 < o
  /-- 15 rows fit -/
  hH : 15 * (o * o) ≤ H
  hHW : 2 * H < 2 ^ W
  hoW : 2 * o ≤ 2 ^ W
  eo : P.o = o
  eW : P.W = W
  eH : P.H = H
  eN : P.N = N
  J1 : P.J1 = ones W N
  J2 : P.J2 = ones (W * (N + 1)) N
  J3o : P.J3o = o * o * (ones W N * ones (W * (N + 1)) N)
  HJ : P.HJ = H * (ones W N * ones (W * (N + 1)) N)
  Tm : P.Tm = ones (W * N) N
  Mb : P.Mb = (2 * o - 1) * ones W N
  Mq : P.Mq = (2 ^ W - 1) * ones (W * (N + 1)) N
  st : P.st = st

variable {P : Par} {N W o H st : ℕ}

theorem D2_const (hW : 0 < W) (c : ℕ) : D2 W N (fun _ _ => c) = c * (ones W N * ones (W * (N + 1)) N) := by
  have h := D2_mul W N c fun _ _ => 1
  have h' := D2_prod W N (fun _ => 1) fun _ => 1
  simp only [mul_one] at h h'
  rw [h, h', ← ones_eq _ _ hW, ← ones_eq _ _ (Nat.mul_pos hW (Nat.succ_pos N))]

theorem rowG_spec (F : Fits P N W o H st) (X : ℕ) : ∃ r : ℕ → ℤ, (∀ i, i < N → |r i| ≤ o) ∧
    ∀ k : ℕ → ℕ → ℕ, (∀ i j, i < N → j < N → 0 ≤ (k i j : ℤ) + r i * r j) →
      ∃ k' : ℕ → ℕ → ℕ, rowG P (D2 W N k) (Nat.land X P.Mb) = D2 W N k' ∧ ∀ i j, i < N → j < N → (k' i j : ℤ) = k i j + r i * r j := by
  obtain ⟨ρ, hρ, e⟩ := row_spec (N := N) F.hW (B := 2 * o - 1) (by have := F.hoW; have := F.ho; omega) X
  have hρ' : ∀ i, i < N → ρ i < 2 ^ W := fun i hi => by have := hρ i hi; have := F.hoW; have := F.ho; omega
  refine ⟨fun i => (ρ i : ℤ) - o, fun i hi => ?_, fun k hk => ?_⟩
  · have := hρ i hi; have := F.ho; rw [abs_le]; constructor <;> push_cast <;> omega
  have hq := spread_spec F.hW F.hN hρ'
  have hJ : 0 < W * (N + 1) := Nat.mul_pos F.hW (Nat.succ_pos N)
  have le : ∀ i j, i < N → j < N → o * (1 * ρ j + ρ i * 1) ≤ k i j + ρ i * ρ j + o * o := fun i j hi hj => by
    have := hk i j hi hj; zify; nlinarith
  refine ⟨fun i j => k i j + ρ i * ρ j + o * o - o * (1 * ρ j + ρ i * 1), ?_, fun i j hi hj => ?_⟩
  · have h1 : D2 W N (fun i j => k i j + ρ i * ρ j + o * o) = D2 W N k + packSum W N ρ * packSum (W * (N + 1)) N ρ + o * o * (ones W N * ones (W * (N + 1)) N) := by
      rw [D2_add W N (fun i j => k i j + ρ i * ρ j) fun _ _ => o * o, D2_add W N k fun i j => ρ i * ρ j, D2_prod, D2_const F.hW]
    have h2 : D2 W N (fun i j => o * (1 * ρ j + ρ i * 1)) = o * (ones W N * packSum (W * (N + 1)) N ρ + ones (W * (N + 1)) N * packSum W N ρ) := by
      rw [D2_mul W N o fun i j => 1 * ρ j + ρ i * 1, D2_add W N (fun _ j => 1 * ρ j) fun i _ => ρ i * 1, D2_prod W N (fun _ => 1) ρ, D2_prod W N ρ fun _ => 1,
        ← ones_eq _ _ F.hW, ← ones_eq _ _ hJ, mul_comm (packSum W N ρ)]
    rw [← D2_sub le, h1, h2]
    show D2 W N k + Nat.land X P.Mb * Nat.land (Nat.land X P.Mb * P.Tm) P.Mq + P.J3o - P.o * (P.J1 * Nat.land (Nat.land X P.Mb * P.Tm) P.Mq + P.J2 * Nat.land X P.Mb) = _
    rw [F.Mb, e, F.Tm, F.Mq, hq, F.J3o, F.eo, F.J1, F.J2]
  · rw [Nat.cast_sub (le i j hi hj)]; push_cast; ring

/-- The packed matrix of `n` more rows. -/
theorem gram_loop (F : Fits P N W o H st) (z : ℕ) : ∀ (n m off : ℕ) (k : ℕ → ℕ → ℕ), m + n ≤ 15 →
    (∀ i j, i < N → j < N → |(k i j : ℤ) - H| ≤ m * (o * o)) →
    ∃ (r : ℕ → ℕ → ℤ) (k' : ℕ → ℕ → ℕ), gramK P z n off (D2 W N k) = D2 W N k' ∧
      (∀ i j, i < N → j < N → (k' i j : ℤ) = k i j + ∑ l ∈ range n, r l i * r l j) ∧ ∀ i j, i < N → j < N → |(k' i j : ℤ) - H| ≤ 15 * (o * o)
  | 0, m, off, k, hm, hk => ⟨fun _ _ => 0, k, rfl, by simp, fun i j hi hj => (hk i j hi hj).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_self_nonneg _))⟩
  | n + 1, m, off, k, hm, hk => by
    obtain ⟨r, hr, h⟩ := rowG_spec F (Nat.shiftRight z off)
    have hrr : ∀ i j, i < N → j < N → |r i * r j| ≤ o * o := fun i j hi hj => by
      rw [abs_mul]; exact mul_le_mul (hr i hi) (hr j hj) (abs_nonneg _) (by positivity)
    have hH : (15 : ℤ) * (o * o) ≤ H := by exact_mod_cast F.hH
    have hm' : (m : ℤ) + 1 ≤ 15 := by exact_mod_cast (by omega : m + 1 ≤ 15)
    obtain ⟨k₁, e₁, h₁⟩ := h k fun i j hi hj => by
      have a := abs_le.1 (hk i j hi hj); have b := abs_le.1 (hrr i j hi hj); nlinarith [mul_self_nonneg (o : ℤ)]
    obtain ⟨r', k', e', h', b'⟩ := gram_loop F z n (m + 1) (Nat.add off P.st) k₁ (by omega) fun i j hi hj => by
      rw [h₁ i j hi hj]; have a := abs_le.1 (hk i j hi hj); have b := abs_le.1 (hrr i j hi hj)
      rw [abs_le]; push_cast; constructor <;> linarith
    refine ⟨fun l => Nat.casesOn l r r', k', ?_, fun i j hi hj => ?_, b'⟩
    · rw [← e', ← e₁]; rfl
    · rw [h' i j hi hj, h₁ i j hi hj, sum_range_succ', add_comm (∑ l ∈ range n, _), ← add_assoc]; rfl

/-- **The packed Gram matrix.** -/
theorem gramK_spec (F : Fits P N W o H st) (z n off : ℕ) (hn : n ≤ 15) : ∃ r : ℕ → ℕ → ℤ, ∀ i j, i < N → j < N →
    ((Nat.land (Nat.shiftRight (gramK P z n off P.HJ) (W * (i + (N + 1) * j))) (mask P.W) : ℕ) : ℤ) = H + ∑ l ∈ range n, r l i * r l j := by
  obtain ⟨r, k, e, h, b⟩ := gram_loop F z n 0 off (fun _ _ => H) (by omega) (by simp)
  refine ⟨r, fun i j hi hj => ?_⟩
  have hH : (15 : ℤ) * (o * o) ≤ H := by exact_mod_cast F.hH
  have lt : ∀ i j, i < N → j < N → k i j < 2 ^ W := fun i j hi hj => by
    have := abs_le.1 (b i j hi hj); have := F.hHW; have : (k i j : ℤ) ≤ 2 * H := by linarith
    omega
  rw [← h i j hi hj, F.HJ, ← D2_const F.hW, e, F.eW, ← slot_D2 lt hi hj]; rfl

end LinesR4.Tree
