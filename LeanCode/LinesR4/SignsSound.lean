import LinesR4.SignsChecker
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Soundness of the checker for the sign classes

`Covered n count masks` says that every sign pattern on `n` vertices is one of the listed patterns, up to a permutation of the vertices and a change of the signs of some vectors. If the checker accepts
a list for `n + 1` vertices, the step from `n` to `n + 1` holds (`step`). Each bit position belongs to one class for `n` vertices and one choice of the new signs. Nothing is assumed about the stored data.
-/

namespace LinesR4.Signs
noncomputable section

def Covered (n count masks : Nat) : Prop :=
  ∀ (S : Fin n → Fin n → Bool), (∀ i j, S i j = S j i) →
    ∃ k, k < count ∧ ∃ (p : Equiv.Perm (Fin n)) (e : Fin n → Bool),
      ∀ i j, i ≠ j → S (p i) (p j) = (e i ^^ e j ^^ rep n masks k i j)

theorem initial : Covered 1 1 0 :=
  fun _ _ => ⟨0, Nat.zero_lt_succ _, Equiv.refl _, fun _ => false,
    fun i j h => False.elim (h (Subsingleton.elim i j))⟩

private theorem low_bit {w l : Nat} (hl : l < w) : (low w).testBit l = true := by
  simpa [show low w = 2 ^ w - 1 from (show (1 : Nat) <<< w - 1 = _ by simp [Nat.shiftLeft_eq]), Nat.testBit_two_pow_sub_one] using hl

private theorem some_bit {n l : Nat} {f : Nat → Nat} :
    (someBit n f).testBit l = true ↔ ∃ i, i < n ∧ (f i).testBit l = true := by
  induction n with
  | zero => simp [someBit]
  | succ n ih =>
    change ((f n) ||| someBit n f).testBit l = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, Nat.lt_succ_iff]
    grind

private theorem every_bit {n l u : Nat} {f : Nat → Nat} (hu : u.testBit l = true) :
    (everyBit u n f).testBit l = true ↔ ∀ i, i < n → (f i).testBit l = true := by
  induction n with
  | zero => simp [everyBit, hu]
  | succ n ih =>
    change ((f n) &&& everyBit u n f).testBit l = true ↔ _
    simp only [Nat.testBit_and, Bool.and_eq_true, ih, Nat.lt_succ_iff]
    grind

private theorem fill_bit {l u x e : Nat} (hu : u.testBit l = true) :
    (fill u x e).testBit l = x.testBit e := by
  change (u * ((x >>> e) &&& 1)).testBit l = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq (x := x)]
  rcases Nat.mod_two_eq_zero_or_one (x / 2^e) with hv|hv <;> simp [hv, hu]

private theorem agree_bit {u x word e l : Nat} (hu : u.testBit l = true) :
    (agree u x word e).testBit l = true ↔ x.testBit l = word.testBit e := by
  have he : ((word.shiftRight e).land 1).beq 1 = word.testBit e := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, show (word.shiftRight e).land 1 = (word >>> e) &&& 1 from rfl,
      Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  rw [agree, he]
  cases word.testBit e <;> simp [Nat.testBit_xor, hu]

private theorem land_bit (x y l : Nat) :
    (Nat.land x y).testBit l = (x.testBit l && y.testBit l) := Nat.testBit_and x y l

private theorem shift_bit (x i l : Nat) :
    (Nat.shiftLeft x i).testBit l = (decide (l ≥ i) && x.testBit (l-i)) := Nat.testBit_shiftLeft x

private theorem tile_bit {w count k r : Nat} {f : Nat → Nat} (hk : k < count) (hr : r < w) :
    (tile w count f).testBit (w*k+r) = (f k).testBit r := by
  rw [Bool.eq_iff_iff, tile, some_bit]
  simp only [shift_bit, land_bit, show low w = 2^w-1 by simp [low,Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  change (∃ i < count, w*k+r ≥ w*i ∧ (f i).testBit (w*k+r-w*i) = true ∧ w*k+r-w*i < w) ↔ _
  refine ⟨?_, fun h => ⟨k,hk,Nat.le_add_right _ _,by simpa using h,by simpa using hr⟩⟩
  rintro ⟨i, -, h₁, hi, h₂⟩
  have h : i = k := by
    rcases lt_trichotomy i k with h|h|h
    · have h' : w*i + w ≤ w*k := (Nat.mul_succ w i) ▸ Nat.mul_le_mul_left w h
      omega
    · exact h
    · have h' : w*k + w ≤ w*i := (Nat.mul_succ w k) ▸ Nat.mul_le_mul_left w h
      omega
  simpa [h] using hi

private theorem encode (d : Nat) (g : Nat → Bool) :
    ∃ r, r < 2 ^ d ∧ ∀ i, i < d → r.testBit i = g i := by
  induction d generalizing g with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ d ih =>
    obtain ⟨r, hr, h⟩ := ih (fun i => g (i+1))
    refine ⟨2*r + (g 0).toNat, ?_, ?_⟩
    · rw [Nat.pow_succ]
      cases g 0 <;> simp [Bool.toNat] <;> omega
    · rintro (_|i) hi
      · cases hg : g 0 <;> simp [Nat.testBit_zero, Nat.add_mod]
      · rw [Nat.testBit_succ, ← h i (Nat.lt_of_succ_lt_succ hi)]
        exact congrArg (fun t => Nat.testBit t i) (by cases g 0 <;> simp [Bool.toNat]; omega)

private theorem unique_col {l n : Nat} {P : Grid} (h : distinct n P = 0)
    (a i j : Fin n) (hi : (P i a).testBit l = true) (hj : (P j a).testBit l = true) :
    i = j := by
  have hn : ¬ (distinct n P).testBit l = true := by simp [h]
  simp only [distinct, some_bit, land_bit, Bool.and_eq_true] at hn
  exact (lt_trichotomy i j).elim
    (fun hlt => False.elim (hn ⟨a,a.isLt,j,j.isLt,i,hlt,hi,hj⟩))
    (fun h' => h'.elim id (fun hlt => False.elim (hn ⟨a,a.isLt,i,i.isLt,j,hlt,hj,hi⟩)))

private theorem perm_exists {l n u : Nat} {P : Grid}
    (hu : u.testBit l = true) (h : goodPerm u n P = true) :
    ∃ p : Equiv.Perm (Fin n), ∀ i a, (P (i : Fin n) (a : Fin n)).testBit l = true ↔ p i = a := by
  simp only [goodPerm, Bool.and_eq_true, Nat.beq_eq] at h
  have hex : ∀ i : Fin n, ∃ a : Fin n, (P i a).testBit l = true := by
    intro i
    obtain ⟨a, ha, hpa⟩ := some_bit.mp ((every_bit (f := fun j => someBit n (P j)) hu).mp (congrArg (fun t : Nat => t.testBit l) h.1.1 |>.trans hu) i i.isLt)
    exact ⟨⟨a,ha⟩,hpa⟩
  let p := fun i => (hex i).choose
  have hp (i : Fin n) : (P i (p i)).testBit l = true := (hex i).choose_spec
  have hinj : Function.Injective p := fun i j he => unique_col h.1.2 (p j) i j (he ▸ hp i) (hp j)
  exact ⟨Equiv.ofBijective p ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, fun i a =>
    ⟨fun ha => unique_col h.2 i (p i) a (hp i) ha,
      fun he => (show p i = a from he) ▸ hp i⟩⟩

private theorem move_bit {l n : Nat} {P : Grid} {p : Equiv.Perm (Fin n)}
    (hp : ∀ i a, (P (i : Fin n) (a : Fin n)).testBit l = true ↔ p i = a)
    (X : Grid) (i j : Fin n) :
    (move n P X i j).testBit l = (X (p i) (p j)).testBit l := by
  rw [Bool.eq_iff_iff, move]
  simp only [some_bit, land_bit, Bool.and_eq_true]
  refine ⟨?_, fun h => ⟨p i,(p i).isLt,(hp _ _).mpr rfl,p j,(p j).isLt,(hp _ _).mpr rfl,h⟩⟩
  rintro ⟨a, ha, hi, b, hb, hj, hX⟩
  rw [(hp i ⟨a,ha⟩).mp hi, (hp j ⟨b,hb⟩).mp hj]
  exact hX

private theorem hit_eq {l u n : Nat} {X : Grid} {word : Nat}
    (hu : u.testBit l = true) (h : (hit u n X word).testBit l = true)
    {i j : Fin n} (hij : i < j) : (X i j).testBit l = word.testBit (edge n i j) := by
  simp only [hit, every_bit hu, agree_bit hu] at h
  exact h j j.isLt i hij

/-- A set bit of the checker supplies a signed relabelling of that input.
The switches are obtained from the first row after the permutation. -/
private theorem hit_lane {n u l out num : Nat} {X P : Grid}
    (hu : u.testBit l = true) (hp : goodPerm u n P = true)
    (hc : (someBit num fun k => hit u n (orient (move n P X)) (entry n out k)) = u) :
    ∃ k, k < num ∧ ∃ (p : Equiv.Perm (Fin n)) (e : Fin n → Bool),
      ∀ i j, i < j → (X (p i) (p j)).testBit l = (e i ^^ e j ^^ rep n out k i j) := by
  obtain ⟨p, hperm⟩ := perm_exists hu hp
  obtain ⟨k,hk,hh⟩ := some_bit.mp (congrArg (fun t : Nat => t.testBit l) hc |>.trans hu)
  refine ⟨k,hk,p,fun i => (move n P X 0 i).testBit l, fun i j hij => ?_⟩
  have hx := hit_eq hu hh hij
  rw [← move_bit hperm, rep, min_eq_left (Fin.lt_def.mp hij).le, max_eq_right (Fin.lt_def.mp hij).le, ← hx]
  change (move n P X i j).testBit l = ((move n P X 0 i).testBit l ^^
    (move n P X 0 j).testBit l ^^ ((move n P X 0 i ^^^ move n P X 0 j ^^^ move n P X i j).testBit l))
  rw [Nat.testBit_xor, Nat.testBit_xor, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private def liftMap {m : Nat} (p : Equiv.Perm (Fin m)) : Fin (m+1) → Fin (m+1) :=
  Fin.snoc (α := fun _ => Fin (m+1)) (fun i => (p i).castSucc) (Fin.last m)

private theorem lift_injective {m : Nat} (p : Equiv.Perm (Fin m)) :
    Function.Injective (liftMap p) := by
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  all_goals simp [liftMap, Fin.castSucc_ne_last, eq_comm (a := Fin.last m)]

private theorem lane_lt {count k r w : Nat} (hk : k < count) (hr : r < w) :
    w*k + r < w*count :=
  lt_of_lt_of_le (Nat.add_lt_add_left hr (w*k))
    ((Nat.mul_succ w k) ▸ Nat.mul_le_mul_left w hk)

private theorem new_edge {m w count masks k r : Nat} (hk : k < count) (hr : r < w)
    (i : Fin m) :
    (source m w count masks i m).testBit (w*k+r) =
       if i.val = 0 then false else r.testBit (i.val-1) := by
  simp only [source, i.isLt.ne, min_eq_left i.isLt.le, max_eq_right i.isLt.le, if_true, if_false]
  split
  · simp
  · rw [tile_bit hk hr]
    simpa using (tile_bit (f := fun a => fill 1 a (i.val-1)) hr (show 0 < 1 by decide)).trans
      (fill_bit (by decide : (1 : Nat).testBit 0 = true))

private theorem old_edge {m w count masks k r : Nat} (hk : k < count) (hr : r < w)
    (i j : Fin m) (hij : i ≠ j) :
    (source m w count masks i j).testBit (w*k+r) = rep m masks k i j := by
  have h : max i.val j.val ≠ m := (max_lt i.isLt j.isLt).ne
  simp only [source, show i.val ≠ j.val from mt Fin.ext hij, h, if_false, tile_bit hk hr, fill_bit (low_bit hr), rep]

private theorem full {n : Nat} {A B : Fin n → Fin n → Bool}
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (h : ∀ i j, i < j → A i j = B i j) (i j : Fin n) (hij : i ≠ j) :
    A i j = B i j :=
  (lt_or_gt_of_ne hij).elim (h i j) (fun e => (hA i j).trans ((h j i e).trans (hB j i)))

private theorem extend_signs {m : Nat} (hm : 0 < m) (F e : Fin m → Bool) :
    ∃ z : Bool, ∃ r, r < 2 ^ (m-1) ∧
      ∀ i : Fin m, F i = (e i ^^ z ^^ (if i.val = 0 then false else r.testBit (i.val-1))) := by
  let o : Fin m := ⟨0,hm⟩
  let z := F o ^^ e o
  let g := fun a => if h : a+1 < m then F ⟨a+1,h⟩ ^^ e ⟨a+1,h⟩ ^^ z else false
  obtain ⟨r,hr,h⟩ := encode (m-1) g
  refine ⟨z,r,hr,fun ⟨a,ha⟩ => ?_⟩
  cases a with
  | zero => simp [z,o,Bool.xor_left_comm]
  | succ a =>
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, h a (by omega), g, dif_pos ha]
    exact (show ∀ x y z : Bool, x = (y ^^ z ^^ (x ^^ y ^^ z)) by decide) _ _ _

private theorem source_flip (m w count masks i j : Nat) :
    source m w count masks i j = source m w count masks j i := by
  simp only [source, eq_comm (a:=i) (b:=j), min_comm i j, max_comm i j]

/-- First cover the deletion, then extend its permutation by the last vertex.
Choose the last switch to make edge (0,m) positive. The remaining bits give
the address within the block for that deletion. -/
private theorem source_lane {m count masks : Nat} (hm : 0 < m) (cov : Covered m count masks)
    (S : Fin (m+1) → Fin (m+1) → Bool) (hs : ∀ i j, S i j = S j i) :
    ∃ l, l < 2^(m-1)*count ∧ ∃ (p : Equiv.Perm (Fin (m+1))) (e : Fin (m+1) → Bool),
      ∀ i j, i ≠ j → S (p i) (p j) = (e i ^^ e j ^^
        (source m (2^(m-1)) count masks i j).testBit l) := by
  obtain ⟨k,hk,p,e,hp⟩ := cov (fun i j => S i.castSucc j.castSucc) (fun i j => hs _ _)
  obtain ⟨z,r,hr,he⟩ := extend_signs hm (fun i => S (p i).castSucc (Fin.last m)) e
  let q := Equiv.ofBijective (liftMap p)
    ⟨lift_injective p, Finite.injective_iff_surjective.mp (lift_injective p)⟩
  let d : Fin (m+1) → Bool := Fin.snoc (α := fun _ => Bool) e z
  refine ⟨_,lane_lt hk hr,q,d,?_⟩
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [q, d, Equiv.ofBijective_apply, liftMap, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.val_castSucc, Fin.val_last]
  case last.last => exact fun heq => False.elim (heq rfl)
  case last.cast j =>
    exact fun _ => by rw [hs, he, source_flip, new_edge hk hr, Bool.xor_comm z]
  case cast.last i =>
    exact fun _ => by rw [he, new_edge hk hr]
  case cast.cast i j =>
    exact fun h => by rw [hp i j (mt (congrArg Fin.castSucc) h), old_edge hk hr i j (mt (congrArg Fin.castSucc) h)]

/-- Compose the relabelling from the deletion with the one verified in this lane. -/
theorem step {m count masks num out hints : Nat}
    (hm : 0 < m) (cov : Covered m count masks) (ok : check m count masks num out hints = true) :
    Covered (m+1) num out := by
  intro S hs
  obtain ⟨l,hl,q,d,hq⟩ := source_lane hm cov S hs
  simp only [check, Bool.and_eq_true, Nat.beq_eq] at ok
  obtain ⟨k,hk,p,e,hp⟩ := hit_lane (low_bit hl) ok.1 ok.2
  let t := fun i => d (p i) ^^ e i
  refine ⟨k,hk,p.trans q,t,full
    (A := fun i j => S (q (p i)) (q (p j)))
    (B := fun i j => t i ^^ t j ^^ rep (m+1) out k i j)
    (fun i j => hs _ _) ?_ ?_⟩
  · exact fun i j => by rw [Bool.xor_comm (t i), rep, rep, min_comm, max_comm]
  · exact fun i j hij => by
      rw [hq (p i) (p j) (p.injective.ne hij.ne), hp i j hij]
      simp only [t, Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

end
end LinesR4.Signs
