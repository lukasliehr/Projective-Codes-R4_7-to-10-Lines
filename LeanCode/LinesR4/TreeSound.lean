import LinesR4.TreeLoops

/-!
# Soundness of the checker for the box trees

`no_code`: if the checker accepts the tree of a sign pattern, then no Gram matrix with this sign pattern and inner products between `-c` and `c` satisfies the additional rows.
-/

namespace LinesR4.Tree
open CAP Finset

/-- cut-off subtraction is never less than the true difference -/
theorem sub_cast (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.2 (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (sub_nonpos.2 (by exact_mod_cast h)), Nat.cast_zero]

theorem diaE_cast (P : Par) (t c d : ℕ) : (diaE P t c d : ℝ) = ((P.A : ℝ) - t - (c - P.H)) ^ 2 + 2 * P.A * d := by
  have h : diaE P t c d = ((t + c - (P.A + P.H)) + (P.A + P.H - (t + c))) ^ 2 + 2 * P.A * d := rfl
  have : (((t + c - (P.A + P.H)) + (P.A + P.H - (t + c)) : ℕ) : ℝ) = |(P.A : ℝ) - t - (c - P.H)| := by
    rw [Nat.cast_add, sub_cast, sub_cast]; push_cast
    rcases le_total ((t : ℝ) + c) (P.A + P.H) with g | g
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
  rw [h, Nat.cast_add, Nat.cast_pow, this, sq_abs]; push_cast; ring

/-- The term of an edge is at least its true value plus the constant `Ks`. No bound is needed: the cut-off can only raise it. -/
theorem edgE_ge (P : Par) (hB : P.Bg = P.H * P.H + P.Ks) (ys c u v lo hi h : ℕ) (g : ℝ) (hg : g = P.ka * lo + P.ka * hi + 2 * u + ys - h - 2 * v) :
    (P.Ks : ℝ) + (((c : ℝ) - P.H) ^ 2 + max g 0 * (P.ka * hi) - max (-g) 0 * (P.ka * lo) - (P.ka * lo) * (P.ka * hi)) ≤ edgE P ys c u v lo hi h := by
  have e : edgE P ys c u v lo hi h = (P.Bg + c * c + P.ka * ((P.ka * (lo + hi) + 2 * u + ys - (h + 2 * v)) * hi)) -
      (2 * P.H * c + P.ka * ((h + 2 * v - (P.ka * (lo + hi) + 2 * u + ys)) * lo + P.ka * (lo * hi))) := rfl
  rw [e, sub_cast]
  refine le_trans (le_of_eq ?_) (le_max_left _ _)
  have h1 : ((P.ka * (lo + hi) + 2 * u + ys - (h + 2 * v) : ℕ) : ℝ) = max g 0 := by rw [sub_cast, hg]; push_cast; congr 1; ring
  have h2 : ((h + 2 * v - (P.ka * (lo + hi) + 2 * u + ys) : ℕ) : ℝ) = max (-g) 0 := by rw [sub_cast, hg]; push_cast; congr 1; ring
  rw [hB]; simp only [Nat.cast_add, Nat.cast_mul, h1, h2]; push_cast; ring

theorem edge_term (P : Par) (hB : P.Bg = P.H * P.H + P.Ks) (neg : Bool) {Y c d lo hi h : ℕ} {C D : ℝ} (hc : (c : ℝ) = P.H + C) (hd : (d : ℝ) = P.H + D) :
    (P.Ks : ℝ) + edgeR (if neg = true then -1 else 1) C D (h - Y) (P.ka * lo) (P.ka * hi) ≤ ((if neg = true then edgE P Y c c d lo hi h else edgE P Y c d c lo hi h : ℕ) : ℝ) := by
  have hC : (c : ℝ) - P.H = C := by rw [hc]; ring
  cases neg
  · refine le_trans (le_of_eq ?_) (edgE_ge P hB Y c d c lo hi h (P.ka * lo + P.ka * hi + 2 * 1 * (D - C) - (h - Y)) (by rw [hc, hd]; ring))
    rw [hC]; simp [edgeR]
  · refine le_trans (le_of_eq ?_) (edgE_ge P hB Y c c d lo hi h (P.ka * lo + P.ka * hi + 2 * -1 * (D - C) - (h - Y)) (by rw [hc, hd]; ring))
    rw [hC]; simp [edgeR]

/-! ## The constants of a case -/

/-- the cases for which the packing is proved -/
def parOk (N f g _A : ℕ) : Bool := decide ((N = 7 ∨ N = 8 ∨ N = 9) ∧ g < 8 ∧ g ≤ 2 * f ∧ 2 ≤ f)

theorem fits_mkPar {N f g A : ℕ} (hN : 0 < N) (hf : 2 ≤ f) : Fits (mkPar N f g A) N (3 * (f + 2)) (2 ^ (f + 1)) (2 ^ (2 * f + 6)) (10 * (f + 2)) where
  hN := hN
  hW := by omega
  ho := Nat.two_pow_pos _
  hH := by
    rw [← pow_add, show 2 * f + 6 = 4 + (f + 1 + (f + 1)) by ring, pow_add 2 4]; exact Nat.mul_le_mul_right _ (by norm_num)
  hHW := by rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  hoW := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  eo := rfl
  eW := rfl
  eH := rfl
  eN := rfl
  J1 := rfl
  J2 := rfl
  J3o := rfl
  HJ := rfl
  Tm := rfl
  Mb := by rw [← pow_succ']; rfl
  Mq := rfl
  st := rfl

theorem eds_eq (N f g A : ℕ) : (mkPar N f g A).eds = (prs N).map fun p => 3 * (f + 2) * (p.1 + (N + 1) * p.2) := by
  simp only [mkPar, prs, List.map_flatMap, List.map_map]; rfl

theorem dia_eq (N f g A : ℕ) : (mkPar N f g A).dia = (List.range N).map fun i => 3 * (f + 2) * (i * (N + 2)) := rfl

/-! ## The leaf -/

theorem leaf_sound {P : Par} {N W o H st : ℕ} (F : Fits P N W o H st) (hE : EdgeOk N) (hN : 4 ≤ N) (hBg : P.Bg = P.H * P.H + P.Ks)
    (heds : P.eds = (prs N).map fun p => W * (p.1 + (N + 1) * p.2)) (hdia : P.dia = (List.range N).map fun i => W * (i * (N + 2)))
    {c : ℝ} {G : Fin N → Fin N → ℝ} (hG : Code N c G) {sg z box : ℕ} {rows : List (ℕ × ℕ)}
    (h : leafK P sg rows box z = true) (ok : rowsOk (prs N).length rows = true)
    (hs : ∀ i j : Fin N, i < j → 0 ≤ (if sg.testBit (Signs.edge N i j) then -1 else 1 : ℝ) * G i j)
    (hr : ∀ r ∈ rows, (∑ i : Fin N, ∑ j : Fin N, if i < j then (((slot 64 r.1 (Signs.edge N i j) : ℕ) : ℝ) - 1) * |G i j| else 0) * P.A ≤ r.2)
    (hbox : ∀ i j : Fin N, i < j → (P.ka : ℝ) * loB box (Signs.edge N i j) ≤ P.A * |G i j| ∧ P.A * |G i j| ≤ P.ka * hiB box (Signs.edge N i j)) :
    False := by
  obtain ⟨y, hy, e⟩ := rowK_eq z (fun off L b ys => ineqK P sg box (Nat.land (Nat.shiftRight z 8) 281474976710655) (gramK P z (Nat.land z 15) off P.HJ)
    (gramK P z (Nat.land (Nat.shiftRight z 4) 15) (Nat.add off (Nat.mul P.st (Nat.land z 15))) P.HJ) L b ys) rows 56 0 0 0
  have h : _ = true := e.symm.trans h
  simp only [zero_add] at h
  obtain ⟨R, hR⟩ := gramK_spec F z (Nat.land z 15) (56 + 48 * rows.length) Nat.and_le_right
  obtain ⟨V, hV⟩ := gramK_spec F z (Nat.land (Nat.shiftRight z 4) 15) (Nat.add (56 + 48 * rows.length) (Nat.mul P.st (Nat.land z 15))) Nat.and_le_right
  revert h hR hV
  generalize gramK P z (Nat.land z 15) (56 + 48 * rows.length) P.HJ = zc
  generalize gramK P z (Nat.land (Nat.shiftRight z 4) 15) (Nat.add (56 + 48 * rows.length) (Nat.mul P.st (Nat.land z 15))) P.HJ = zd
  generalize Nat.land (Nat.shiftRight z 8) 281474976710655 = t
  generalize Nat.land z 15 = nR
  generalize Nat.land (Nat.shiftRight z 4) 15 = nV
  intro h hR hV
  have hL : ∀ e < (prs N).length, slot 64 (∑ k ∈ range rows.length, y k * (rows.getD k (0, 0)).1) e = _ := fun e he => slot_rows ok hy he
  revert h hL
  generalize ∑ k ∈ range rows.length, y k * (rows.getD k (0, 0)).1 = L
  intro h hL
  set b := ∑ k ∈ range rows.length, y k * (rows.getD k (0, 0)).2 with hb
  set Y := ∑ k ∈ range rows.length, y k with hY
  have h' : diaK P (mask P.W) t zc zd P.dia + 2 * (edgK P Y (mask P.W) zc zd P.eds sg box L + b) < (P.N - 4) * (t * t) + 2 * (P.A * P.H * P.N + P.eds.length * P.Ks) := Nat.le_of_ble_eq_true h
  rw [F.eN] at h'
  let C : Fin N → Fin N → ℝ := fun i j => ∑ r ∈ range nR, ((R r i : ℤ) : ℝ) * R r j
  let D : Fin N → Fin N → ℝ := fun i j => ∑ r ∈ range nV, ((V r i : ℤ) : ℝ) * V r j
  have cC : ∀ i j : Fin N, ((Nat.land (Nat.shiftRight zc (W * (i + (N + 1) * j))) (mask P.W) : ℕ) : ℝ) = P.H + C i j := fun i j => by
    have := congrArg (fun x : ℤ => (x : ℝ)) (hR i j i.2 j.2); rw [F.eH]; push_cast at this; exact this
  have cD : ∀ i j : Fin N, ((Nat.land (Nat.shiftRight zd (W * (i + (N + 1) * j))) (mask P.W) : ℕ) : ℝ) = P.H + D i j := fun i j => by
    have := congrArg (fun x : ℤ => (x : ℝ)) (hV i j i.2 j.2); rw [F.eH]; push_cast at this; exact this
  -- the diagonal
  have e1 : ((diaK P (mask P.W) t zc zd P.dia : ℕ) : ℝ) = ∑ i : Fin N, (((P.A : ℝ) - t - C i i) ^ 2 + 2 * P.A * D i i) + 2 * P.A * P.H * N := by
    rw [diaK_eq, hdia, List.length_map, List.length_range, sum_range, Nat.cast_sum]
    have : ∀ i : Fin N, ((diaE P t (Nat.land (Nat.shiftRight zc (((List.range N).map fun i => W * (i * (N + 2))).getD i 0)) (mask P.W))
        (Nat.land (Nat.shiftRight zd (((List.range N).map fun i => W * (i * (N + 2))).getD i 0)) (mask P.W)) : ℕ) : ℝ) = (((P.A : ℝ) - t - C i i) ^ 2 + 2 * P.A * D i i) + 2 * P.A * P.H := fun i => by
      have e : ((List.range N).map fun i => W * (i * (N + 2))).getD i 0 = W * (i + (N + 1) * i) := by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]; ring
      rw [e, diaE_cast, cC, cD]
      ring
    rw [sum_congr rfl fun i _ => this i, sum_add_distrib]; simp; ring
  -- the edges
  let s : Fin N → Fin N → ℝ := fun i j => if sg.testBit (Signs.edge N i j) then -1 else 1
  let lo : Fin N → Fin N → ℝ := fun i j => P.ka * loB box (Signs.edge N i j)
  let hi : Fin N → Fin N → ℝ := fun i j => P.ka * hiB box (Signs.edge N i j)
  let l : Fin N → Fin N → ℝ := fun i j => (slot 64 L (Signs.edge N i j) : ℝ) - Y
  have e2 : (∑ i, ∑ j, if i < j then edgeR (s i j) (C i j) (D i j) (l i j) (lo i j) (hi i j) else 0) + (P.eds.length : ℝ) * P.Ks ≤ (edgK P Y (mask P.W) zc zd P.eds sg box L : ℕ) := by
    have len : P.eds.length = (prs N).length := by rw [heds, List.length_map]
    rw [edgK_eq, len, Nat.cast_sum]
    have k : ((prs N).length : ℝ) * P.Ks = ∑ i : Fin N, ∑ j : Fin N, if i < j then (P.Ks : ℝ) else 0 := by
      rw [← sum_edges hE fun _ => (P.Ks : ℝ)]; simp
    rw [k, sum_edges hE, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases hij : i < j
    · rw [if_pos hij, if_pos hij, if_pos hij, add_comm]
      have e : P.eds.getD (Signs.edge N i j) 0 = W * (i + (N + 1) * j) := by
        have h1 := (hE.1 i j hij).1; have h2 := (hE.1 i j hij).2
        rw [List.getD_eq_getElem _ _ h1] at h2
        rw [heds, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h1), List.getElem_map, h2]
      rw [e, edT]; exact edge_term P hBg _ (cC i j) (cD i j)
    · rw [if_neg hij, if_neg hij, if_neg hij, add_zero]
  -- the rows
  have e3 : (∑ i, ∑ j, if i < j then l i j * (P.A * |G i j|) else 0) ≤ (b : ℝ) := by
    have : ∀ i j : Fin N, (if i < j then l i j * (P.A * |G i j|) else 0) =
        ∑ k ∈ range rows.length, (y k : ℝ) * ((if i < j then (((slot 64 (rows.getD k (0, 0)).1 (Signs.edge N i j) : ℕ) : ℝ) - 1) * |G i j| else 0) * P.A) := fun i j => by
      by_cases hij : i < j
      · simp only [if_pos hij, l]
        rw [hL _ (hE.1 i j hij).1, hY]; push_cast
        rw [← sum_sub_distrib, sum_mul]; exact sum_congr rfl fun k _ => by ring
      · simp [if_neg hij]
    simp only [this]
    have sw : ∑ i : Fin N, ∑ j : Fin N, ∑ k ∈ range rows.length, (y k : ℝ) * ((if i < j then (((slot 64 (rows.getD k (0, 0)).1 (Signs.edge N i j) : ℕ) : ℝ) - 1) * |G i j| else 0) * P.A) =
        ∑ k ∈ range rows.length, (y k : ℝ) * ((∑ i : Fin N, ∑ j : Fin N, if i < j then (((slot 64 (rows.getD k (0, 0)).1 (Signs.edge N i j) : ℕ) : ℝ) - 1) * |G i j| else 0) * P.A) := by
      rw [sum_swap3]; simp only [mul_sum, sum_mul]
    rw [sw, hb]; push_cast
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hr _ ?_) (Nat.cast_nonneg _)
    rw [List.getD_eq_getElem _ _ (mem_range.1 hk)]; exact List.getElem_mem _
  refine leaf_real hG (A := P.A) (T := t) (b := b) (Nat.cast_nonneg _) (Nat.cast_nonneg _) nR nV (fun r i => R r i) (fun r i => V r i) s lo hi l
    (fun i j _ => ?_) hs hbox e3 C D (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · simp only [s]; split_ifs <;> simp
  · have h2 : (((diaK P (mask P.W) t zc zd P.dia + 2 * (edgK P Y (mask P.W) zc zd P.eds sg box L + b) : ℕ)) : ℝ) < (((N - 4) * (t * t) + 2 * (P.A * P.H * N + P.eds.length * P.Ks) : ℕ) : ℝ) := Nat.cast_lt.2 h'
    push_cast [Nat.cast_sub hN] at h2
    rw [e1] at h2
    nlinarith [e2, h2]

/-! ## The tree -/

/-- `h e` at the edge `(i, j)` of a packed row -/
def rowH (N : ℕ) (r : ℕ × ℕ) (i j : Fin N) : ℤ := (slot 64 r.1 (Signs.edge N i j) : ℤ) - 1

/-- **Soundness of the tree checker.** `A c ≤ 4 ^ f`. If the checker accepts a tree for the sign pattern `sg` (bit 1 at an edge: negative product) and the rows `∑ h x ≤ b`,
no code of coherence `c` has this sign pattern and satisfies the rows. -/
theorem no_code {N f g A sg : ℕ} {rows : List (ℕ × ℕ)} {t : T} (hP : parOk N f g A = true) (h : classK (mkPar N f g A) sg rows t = true)
    {c : ℝ} (hA : (A : ℝ) * c ≤ 4 ^ f) {G : Fin N → Fin N → ℝ} (hG : Code N c G)
    (hs : ∀ i j : Fin N, i < j → 0 ≤ (if sg.testBit (Signs.edge N i j) then -1 else 1 : ℝ) * G i j)
    (hr : ∀ r ∈ rows, (∑ i : Fin N, ∑ j : Fin N, if i < j then (rowH N r i j : ℝ) * |G i j| else 0) * A ≤ r.2) : False := by
  obtain ⟨hN, hg, hgf, hf⟩ := of_decide_eq_true hP
  have hE := edgeOk hN
  have F := fits_mkPar (N := N) (f := f) (g := g) (A := A) (by omega) hf
  rw [classK, Bool.and_eq_true] at h
  have len : (mkPar N f g A).eds.length = (prs N).length := by rw [eds_eq, List.length_map]
  rw [len] at h
  -- the magnitudes in units of `2 ^ (-g)`
  let X : ℕ → ℝ := fun e => if q : ((prs N).getD e (0, 0)).1 < N ∧ ((prs N).getD e (0, 0)).2 < N then A * |G ⟨_, q.1⟩ ⟨_, q.2⟩| / ((2 ^ (2 * f - g) : ℕ) : ℝ) else 0
  have hX : ∀ i j : Fin N, i < j → X (Signs.edge N i j) = A * |G i j| / ((2 ^ (2 * f - g) : ℕ) : ℝ) := fun i j hij => by
    simp only [X, (hE.1 i j hij).2, i.2, j.2, and_self, dite_true, Fin.eta]
  have pos : (0 : ℝ) < ((2 ^ (2 * f - g) : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos _
  have four : ((2 ^ (2 * f - g) : ℕ) : ℝ) * 2 ^ g = 4 ^ f := by
    push_cast; rw [← pow_add, Nat.sub_add_cancel hgf, pow_mul]; norm_num
  refine treeK_sound (P := mkPar N f g A) (sg := sg) (rows := rows) X (fun z box hz hb => ?_) t _ h.2 (box0_in hg fun e he => ?_)
  · refine leaf_sound F hE (by omega) rfl (eds_eq N f g A) (dia_eq N f g A) hG hz h.1 hs (fun r hr' => ?_) fun i j hij => ?_
    · have := hr r hr'; simp only [rowH, Int.cast_sub, Int.cast_natCast, Int.cast_one] at this; exact this
    · have b := hb (Signs.edge N i j) (by rw [len]; exact (hE.1 i j hij).1)
      rw [hX i j hij, le_div_iff₀ pos, div_le_iff₀ pos] at b
      exact ⟨by rw [mul_comm]; exact b.1, by rw [mul_comm (((mkPar N f g A).ka : ℕ) : ℝ)]; exact b.2⟩
  · rw [len] at he
    obtain ⟨h1, h2, h3⟩ := hE.2 e he
    have := hX ⟨_, h1.trans h2⟩ ⟨_, h2⟩ h1
    rw [h3] at this; rw [this]
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) pos.le, ?_⟩
    rw [div_le_iff₀ pos, mul_comm (2 ^ _ : ℝ)]
    show _ ≤ ((2 ^ (2 * f - g) : ℕ) : ℝ) * 2 ^ g
    rw [four]
    exact (mul_le_mul_of_nonneg_left (hG.coh _ _ (Fin.ne_of_lt h1)) (Nat.cast_nonneg _)).trans hA

end LinesR4.Tree
