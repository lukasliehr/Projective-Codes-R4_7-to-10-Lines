import L10.Reference

/-!
# Ten lines from nine lines

Leave out one of ten lines whose inner products are at most `c9` in absolute value. By the theorem for nine lines the other nine lines are `lines9T` or `lines9A`, up to congruence. In both cases the missing
line is determined: it is the line of `lines10` that was left out (`missing_T`, `missing_A`). No computation is needed.
-/

namespace LinesR4
open Finset
open scoped RealInnerProductSpace

/-- The numbers of `lines10`: `q = 1/√3`, `p = √3 c`, `h = √c`. -/
structure Num (q p h c : ℝ) : Prop where
  qq : q * q = 1 / 3
  pp : p * p = 1 - c
  qp : q * p = c
  hh : h * h = c
  q0 : 0 < q
  p0 : 0 < p
  h0 : 0 < h
  c1 : 1 / 3 < c
  c2 : c < 1 / 2

theorem num : Num (1 / √3) (√3 * c9) √c9 c9 :=
  have c0 : 0 < c9 := by linarith [c9_lo]
  ⟨num10.1, num10.2.1, num10.2.2.1, num10.2.2.2, by positivity, by positivity, by positivity, c9_lo, c9_hi⟩

variable {q p h c : ℝ}

/-- The tests against the six axial lines leave only the diagonals of the cube. -/
theorem Num.diag (n : Num q p h c) {a b d z : ℝ} (e : a ^ 2 + b ^ 2 + d ^ 2 + z ^ 2 = 1) (ha : p * |a| + h * |z| ≤ c) (hb : p * |b| + h * |z| ≤ c)
    (hd : p * |d| + h * |z| ≤ c) : z = 0 ∧ (a = q ∨ a = -q) ∧ (b = q ∨ b = -q) ∧ (d = q ∨ d = -q) := by
  obtain ⟨qq, pp, qp, hh, q0, p0, h0, c1, c2⟩ := n
  obtain ⟨t, t0, ht⟩ : ∃ t, 0 ≤ t ∧ |z| = h * t := ⟨|z| / h, by positivity, by field_simp⟩
  have c0 : 0 < c := by linarith
  have bd : ∀ x : ℝ, p * |x| + h * |z| ≤ c → |x| ≤ q * (1 - t) := fun x hx => by
    have : c * |x| ≤ c * (q * (1 - t)) := by
      have := mul_le_mul_of_nonneg_left hx q0.le
      rw [ht] at this
      linear_combination this - |x| * qp - q * t * hh
    exact le_of_mul_le_mul_left this c0
  have sq : ∀ x : ℝ, |x| ≤ q * (1 - t) → x ^ 2 ≤ (1 - t) ^ 2 / 3 := fun x hx => by
    have := mul_self_le_mul_self (abs_nonneg x) hx
    rw [abs_mul_abs_self] at this
    linear_combination this + (1 - t) ^ 2 * qq
  have ha' := bd a ha; have hb' := bd b hb; have hd' := bd d hd
  have t1 : t ≤ 1 := by
    have := (abs_nonneg a).trans ha'
    by_contra h'; nlinarith
  have zz : z ^ 2 = c * t ^ 2 := by rw [← sq_abs, ht]; linear_combination t ^ 2 * hh
  have t00 : t = 0 := by
    have h1 := sq a ha'; have h2 := sq b hb'; have h3 := sq d hd'
    by_contra h'
    have tp : 0 < t := lt_of_le_of_ne t0 (Ne.symm h')
    have : 0 ≤ t * (-2 + (1 + c) * t) := by linarith
    nlinarith
  subst t00
  have z0 : z = 0 := by rw [← abs_eq_zero, ht, mul_zero]
  have h1 := sq a ha'; have h2 := sq b hb'; have h3 := sq d hd'
  rw [z0] at e
  have s : ∀ x : ℝ, x ^ 2 = 1 / 3 → x = q ∨ x = -q := fun x hx => sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination hx - qq)
  exact ⟨z0, s a (by linarith), s b (by linarith), s d (by linarith)⟩

/-- The tests against the four tetrahedral lines and five axial lines leave only the sixth axial line. -/
theorem Num.axis (n : Num q p h c) {a b d z : ℝ} (e : a ^ 2 + b ^ 2 + d ^ 2 + z ^ 2 = 1) (z0 : 0 ≤ z)
    (t1 : |a + b + d| ≤ p) (t2 : |a - b - d| ≤ p) (t3 : |-a + b - d| ≤ p) (t4 : |-a - b + d| ≤ p)
    (ha : p * |a| + h * z ≤ c) (hb : p * |b| + h * z ≤ c) (hd : p * d + h * z ≤ c) : a = 0 ∧ b = 0 ∧ d = -p ∧ z = h := by
  obtain ⟨qq, pp, qp, hh, q0, p0, h0, c1, c2⟩ := n
  have s : |a| + |b| + |d| ≤ p := by
    rw [abs_le] at t1 t2 t3 t4
    rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases abs_cases b with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rcases abs_cases d with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h1, h2, h3] <;> linarith
  have a0 := abs_nonneg a; have b0 := abs_nonneg b; have d0 := abs_nonneg d
  have zh : h ≤ z := by
    have h1 := mul_self_le_mul_self (by positivity) s
    have h2 := mul_nonneg a0 b0; have h3 := mul_nonneg a0 d0; have h4 := mul_nonneg b0 d0
    refine abs_le_of_sq_le_sq' ?_ z0 |>.2
    have := sq_abs a; have := sq_abs b; have := sq_abs d
    nlinarith
  have hz : c ≤ h * z := by rw [← hh]; exact mul_le_mul_of_nonneg_left zh h0.le
  have a1 : a = 0 := by
    rw [← abs_eq_zero]; refine le_antisymm ?_ a0
    by_contra h'; have := mul_pos p0 (not_le.1 h'); linarith
  have b1 : b = 0 := by
    rw [← abs_eq_zero]; refine le_antisymm ?_ b0
    by_contra h'; have := mul_pos p0 (not_le.1 h'); linarith
  have z1 : z = h := by
    refine le_antisymm (le_of_mul_le_mul_left ?_ h0) zh
    have := mul_nonneg p0.le a0; linarith
  have d1 : d ≤ 0 := by
    by_contra h'; have := mul_pos p0 (not_le.1 h'); linarith
  refine ⟨a1, b1, ?_, z1⟩
  rw [a1, b1, z1] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show d ^ 2 = p ^ 2 by linear_combination e - pp - hh) with h' | h'
  · linarith
  · exact h'

theorem abs_pair {x y c : ℝ} (h1 : |x + y| ≤ c) (h2 : |-x + y| ≤ c) : |x| + |y| ≤ c := by
  rw [abs_le] at h1 h2
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases abs_cases y with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h, h'] <;> linarith

theorem norm_sum4 {v : E4} (hv : ‖v‖ = 1) : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
  have := inner_sum4 v v
  rw [real_inner_self_eq_norm_sq, hv, Fin.sum_univ_four] at this
  linear_combination -this

theorem ext4 {v w : E4} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) (h3 : v 3 = w 3) : v = w := by
  ext i; fin_cases i <;> assumption

/-- The six axial lines and three tetrahedral lines determine the fourth tetrahedral line. -/
theorem missing_T {v : E4} (hv : ‖v‖ = 1) (h : ∀ i : Fin 9, |⟪lines9T i, v⟫| ≤ c9) : v = lines10 0 ∨ v = -lines10 0 := by
  have n := num
  change ∀ i : Fin 9, |⟪mk10 (1 / √3) (√3 * c9) √c9 i.succ, v⟫| ≤ c9 at h
  change v = mk10 (1 / √3) (√3 * c9) √c9 0 ∨ v = -mk10 (1 / √3) (√3 * c9) √c9 0
  revert h n
  generalize 1 / √3 = q; generalize √3 * c9 = p; generalize √c9 = k; generalize c9 = c
  intro n h
  simp only [inner_sum4, Fin.sum_univ_four] at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8
  clear h
  simp [mk10] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have ab : ∀ x y z : ℝ, |x * y + z * v 3| ≤ c → |-(x * y) + z * v 3| ≤ c → 0 < x → 0 < z → x * |y| + z * |v 3| ≤ c := fun x y z g1 g2 x0 z0 => by
    have := abs_pair g1 g2
    rwa [abs_mul, abs_mul, abs_of_pos x0, abs_of_pos z0] at this
  obtain ⟨z0, ha, hb, hd⟩ := n.diag (norm_sum4 hv) (ab _ _ _ h3 h4 n.p0 n.h0) (ab _ _ _ h5 h6 n.p0 n.h0) (ab _ _ _ h7 h8 n.p0 n.h0)
  have qq := n.qq; have c2 := n.c2
  rw [abs_le] at h0 h1 h2
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hd with hd | hd <;> rw [ha, hb, hd] at h0 h1 h2 <;>
    first
    | (exfalso; linarith)
    | (left; refine ext4 ?_ ?_ ?_ ?_ <;> simp [mk10, ha, hb, hd, z0]; done)
    | (right; refine ext4 ?_ ?_ ?_ ?_ <;> simp [mk10, ha, hb, hd, z0])

/-- The four tetrahedral lines and five axial lines determine the sixth axial line; `v` is oriented upwards. -/
theorem missing_A' {v : E4} (hv : ‖v‖ = 1) (h : ∀ i : Fin 9, |⟪lines9A i, v⟫| ≤ c9) (z0 : 0 ≤ v 3) : v = lines10 9 := by
  have n := num
  change ∀ i : Fin 9, |⟪mk10 (1 / √3) (√3 * c9) √c9 i.castSucc, v⟫| ≤ c9 at h
  change v = mk10 (1 / √3) (√3 * c9) √c9 9
  revert h n
  generalize 1 / √3 = q; generalize √3 * c9 = p; generalize √c9 = k; generalize c9 = c
  intro n h
  simp only [inner_sum4, Fin.sum_univ_four] at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8
  clear h
  simp [mk10] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have ab : ∀ x y z : ℝ, |x * y + z * v 3| ≤ c → |-(x * y) + z * v 3| ≤ c → 0 < x → 0 < z → x * |y| + z * v 3 ≤ c := fun x y z g1 g2 x0 z1 => by
    have := abs_pair g1 g2
    rwa [abs_mul, abs_mul, abs_of_pos x0, abs_of_pos z1, abs_of_nonneg z0] at this
  have tt : ∀ x y : ℝ, y = q * x → |y| ≤ c → |x| ≤ p := fun x y e g => by
    rw [e, abs_mul, abs_of_pos n.q0, ← n.qp] at g
    exact le_of_mul_le_mul_left g n.q0
  obtain ⟨ha, hb, hd, hz⟩ := n.axis (norm_sum4 hv) z0 (tt _ _ (by ring) h0) (tt _ _ (by ring) h1) (tt _ _ (by ring) h2) (tt _ _ (by ring) h3)
    (ab _ _ _ h4 h5 n.p0 n.h0) (ab _ _ _ h6 h7 n.p0 n.h0) (le_of_abs_le h8)
  exact ext4 (by simp [mk10, ha]) (by simp [mk10, hb]) (by simp [mk10, hd]) (by simp [mk10, hz])

/-- The four tetrahedral lines and five axial lines determine the sixth axial line. -/
theorem missing_A {v : E4} (hv : ‖v‖ = 1) (h : ∀ i : Fin 9, |⟪lines9A i, v⟫| ≤ c9) : v = lines10 9 ∨ v = -lines10 9 := by
  rcases le_total 0 (v 3) with z | z
  · exact .inl (missing_A' hv h z)
  · right
    rw [← missing_A' (v := -v) (by rw [norm_neg, hv]) (fun i => by rw [inner_neg_right, abs_neg]; exact h i) (by simpa using z), neg_neg]

/-- nine lines congruent to `lines10` without the line `k`, and the missing line -/
theorem congruent_ten {Y : Fin 10 → E4} {X : Fin 9 → E4} {f : Fin 9 → Fin 10} {k : Fin 10} (hf : Function.Injective f) (hk : ∀ i, f i ≠ k)
    (hX : ∀ i, X i = lines10 (f i)) (hY : ‖Y (Fin.last 9)‖ = 1) (hc : CoherenceLE Y c9) (h : Congruent X fun i => Y i.castSucc)
    (m : ∀ v : E4, ‖v‖ = 1 → (∀ i, |⟪X i, v⟫| ≤ c9) → v = lines10 k ∨ v = -lines10 k) : Congruent lines10 Y := by
  obtain ⟨R, σ, ε, hε, h⟩ := h
  have hv : R.symm (Y (Fin.last 9)) = lines10 k ∨ R.symm (Y (Fin.last 9)) = -lines10 k := by
    refine m _ (by rw [LinearIsometryEquiv.norm_map, hY]) fun i => ?_
    have e := h (σ.symm i)
    rw [Equiv.apply_symm_apply] at e
    have : ⟪Y (σ.symm i).castSucc, Y (Fin.last 9)⟫ = ε (σ.symm i) * ⟪X i, R.symm (Y (Fin.last 9))⟫ := by
      show ⟪(fun i => Y (Fin.castSucc i)) (σ.symm i), _⟫ = _
      rw [e, real_inner_smul_left, ← R.inner_map_map (X i), R.apply_symm_apply]
    have c := hc (σ.symm i).castSucc (Fin.last 9) (Fin.castSucc_lt_last _).ne
    rwa [this, abs_mul, IsSign.abs (ε := ε) hε, one_mul] at c
  obtain ⟨δ, hδ, hv⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ Y (Fin.last 9) = δ • R (lines10 k) := by
    rcases hv with hv | hv
    · exact ⟨1, .inl rfl, by rw [one_smul, ← hv, R.apply_symm_apply]⟩
    · exact ⟨-1, .inr rfl, by rw [neg_one_smul, ← map_neg, ← hv, R.apply_symm_apply]⟩
  let g : Fin 10 → Fin 10 := Fin.lastCases k fun i => f (σ i)
  have gl : g (Fin.last 9) = k := Fin.lastCases_last ..
  have gc : ∀ i : Fin 9, g i.castSucc = f (σ i) := fun i => Fin.lastCases_castSucc ..
  have gi : Function.Injective g := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;> simp only [gl, gc]
    · exact fun _ => trivial
    · intro e; exact absurd e.symm (hk _)
    · intro e; exact absurd e (hk _)
    · intro e; rw [σ.injective (hf e)]
  obtain ⟨η, ηl, ηc⟩ : ∃ η : Fin 10 → ℝ, η (Fin.last 9) = δ ∧ ∀ i : Fin 9, η i.castSucc = ε i :=
    ⟨Fin.snoc (α := fun _ => ℝ) ε δ, Fin.snoc_last .., fun i => Fin.snoc_castSucc ..⟩
  refine ⟨R, Equiv.ofBijective g (Finite.injective_iff_bijective.1 gi), η, fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [ηl]; exact hδ
    · rw [ηc]; exact hε i
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [ηl, Equiv.ofBijective_apply, gl, hv]
    · rw [ηc, Equiv.ofBijective_apply, gc, ← hX]; exact h i

/-- **The theorem for ten lines follows from the theorem for nine lines.** -/
theorem ten_of_nine (h : Lines9) : Lines10 := by
  refine ⟨isPacking10, fun Y hY => ?_⟩
  obtain ⟨-, -, -, h⟩ := h
  have m : CoherenceLE Y c9 → Congruent lines10 Y := fun hc => by
    have h9 := (h (fun i => Y i.castSucc) fun i => hY _).2.1 fun i j hij => hc _ _ fun e => hij (Fin.castSucc_injective _ e)
    rcases h9 with h9 | h9
    · exact congruent_ten (Fin.succ_injective _) (fun i => Fin.succ_ne_zero i) (fun _ => rfl) (hY _) hc h9 fun v => missing_T
    · exact congruent_ten (k := 9) (Fin.castSucc_injective _) (fun i => (Fin.castSucc_lt_last i).ne) (fun _ => rfl) (hY _) hc h9 fun v => missing_A
  refine ⟨?_, m, fun h => h.coherenceLE isPacking10.2.1⟩
  by_contra no
  simp only [CoherenceGE, not_exists, not_and, not_le] at no
  obtain ⟨i, j, hij, h'⟩ := (m fun i j hij => (no i j hij).le).coherenceGE isPacking10.coherenceGE
  exact absurd h' (not_le.2 (no i j hij))

end LinesR4
