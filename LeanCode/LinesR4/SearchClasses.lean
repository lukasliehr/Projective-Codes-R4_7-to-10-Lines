import LinesR4.Gram
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# From sign classes to the search

1. `Cover`: every symmetric array of signs is, after renumbering and changes of signs, one of the patterns `rep k`, `k < K`; see `LinesR4.Signs`.
2. In a class with symmetries we may take the numbering for which the absolute values of some chosen pairs are lexicographically least (`exists_least`). This justifies the ordering rows.
3. `Excl`: the box tree of a class excludes all Gram matrices with this sign pattern that satisfy the ordering rows and are outside of the contact neighbourhoods.

The result is `noOther_of`: every Gram matrix is, up to numbering and signs, in one of the contact neighbourhoods.
-/

namespace LinesR4
open Finset

variable {N : ℕ} {c : ℝ}

/-- `true` is the negative sign -/
def sg (b : Bool) : ℝ := cond b (-1) 1

@[simp] theorem sg_mul (a b : Bool) : sg a * sg b = sg (a ^^ b) := by cases a <;> cases b <;> simp [sg]
theorem sg_sign (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

/-- the products of `G` have the signs `s` (`true` = negative, no condition at a zero) -/
def Pat (s : Fin N → Fin N → Bool) (G : Fin N → Fin N → ℝ) : Prop := ∀ i j, i ≠ j → 0 ≤ sg (s i j) * G i j

/-- every sign pattern of `N` lines is one of the `K` patterns `rep k`, up to renumbering and switching -/
def Cover (N K : ℕ) (rep : ℕ → Fin N → Fin N → Bool) : Prop :=
  ∀ S : Fin N → Fin N → Bool, (∀ i j, S i j = S j i) →
    ∃ k : ℕ, k < K ∧ ∃ (p : Equiv.Perm (Fin N)) (e : Fin N → Bool), ∀ i j, i ≠ j → S (p i) (p j) = (e i ^^ e j ^^ rep k i j)

theorem Cover.code {K : ℕ} {rep : ℕ → Fin N → Fin N → Bool} (h : Cover N K rep) {G : Fin N → Fin N → ℝ} (hG : Code N c G) :
    ∃ k < K, ∃ G', Same G G' ∧ Pat (rep k) G' := by
  obtain ⟨k, hk, p, e, h⟩ := h (fun i j => decide (G i j < 0)) fun i j => by rw [hG.symm i j]
  refine ⟨k, hk, act p (fun i => sg (e i)) G, ⟨p, _, fun i => sg_sign _, rfl⟩, fun i j hij => ?_⟩
  have : sg (rep k i j) * (sg (e i) * sg (e j)) = sg (decide (G (p i) (p j) < 0)) := by
    rw [h i j hij, sg_mul, sg_mul]; congr 1; cases rep k i j <;> cases e i <;> cases e j <;> rfl
  rw [act, ← mul_assoc, this]
  by_cases g : G (p i) (p j) < 0
  · rw [decide_eq_true g]; simp only [sg, cond_true]; linarith
  · rw [decide_eq_false g]; simp only [sg, cond_false]; linarith

/-! ### The lexicographically least numbering -/

theorem lexmin {α β : Type*} (F : β → α → ℝ) (es : List β) : ∀ O : Set α, O.Finite → O.Nonempty →
    ∃ g ∈ O, ∀ es₁ e es₂, es = es₁ ++ e :: es₂ → ∀ g' ∈ O, (∀ f ∈ es₁, F f g' = F f g) → F e g ≤ F e g' := by
  induction es with
  | nil => exact fun O _ ⟨g, hg⟩ => ⟨g, hg, fun es₁ e es₂ h => by simp at h⟩
  | cons e₀ es ih =>
    intro O hO hn
    obtain ⟨g₀, h₀, m₀⟩ := hO.exists_minimalFor (F e₀) O hn
    have m₀ : ∀ g ∈ O, F e₀ g₀ ≤ F e₀ g := fun g hg => (le_total _ _).elim id fun h => m₀ hg h
    obtain ⟨g, ⟨hg, eg⟩, m⟩ := ih {g ∈ O | F e₀ g = F e₀ g₀} (hO.subset fun _ h => h.1) ⟨g₀, h₀, rfl⟩
    refine ⟨g, hg, fun es₁ e es₂ h g' hg' hf => ?_⟩
    cases es₁ with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj h
      rw [eg]; exact m₀ _ hg'
    | cons f es₁ =>
      obtain ⟨rfl, h₁⟩ := List.cons.inj h
      exact m es₁ e es₂ h₁ g' ⟨hg', by rw [hf _ List.mem_cons_self, eg]⟩ fun f' hf' => hf f' (List.mem_cons_of_mem _ hf')

/-- `q` with the switching `δ` is a symmetry of the sign pattern `s` -/
def Auto (s : Fin N → Fin N → Bool) (q : Equiv.Perm (Fin N)) (δ : Fin N → Bool) : Prop := ∀ i j, i ≠ j → s (q i) (q j) = (δ i ^^ δ j ^^ s i j)

theorem Auto.pat {s : Fin N → Fin N → Bool} {q : Equiv.Perm (Fin N)} {δ : Fin N → Bool} (h : Auto s q δ) {G : Fin N → Fin N → ℝ} (hG : Pat s G) :
    Pat s (act q (fun i => sg (δ i)) G) := fun i j hij => by
  have := hG (q i) (q j) fun e => hij (q.injective e)
  rw [h i j hij] at this
  rw [act, ← mul_assoc, sg_mul, sg_mul]
  convert this using 3; cases s i j <;> cases δ i <;> cases δ j <;> rfl

theorem Auto.comp {s : Fin N → Fin N → Bool} {q q' : Equiv.Perm (Fin N)} {δ δ' : Fin N → Bool} (h : Auto s q δ) (h' : Auto s q' δ') :
    Auto s (q'.trans q) fun i => δ' i ^^ δ (q' i) := fun i j hij => by
  rw [Equiv.trans_apply, Equiv.trans_apply, h _ _ fun e => hij (q'.injective e), h' i j hij]
  beta_reduce
  cases s i j <;> cases δ' i <;> cases δ' j <;> cases δ (q' i) <;> cases δ (q' j) <;> rfl

/-- The products at the pairs `es` are least, in the lexicographic order, among all numberings that keep the sign pattern `s`. -/
def Least (s : Fin N → Fin N → Bool) (es : List (Fin N × Fin N)) (G : Fin N → Fin N → ℝ) : Prop :=
  ∀ q δ, Auto s q δ → ∀ es₁ e es₂, es = es₁ ++ e :: es₂ → (∀ f ∈ es₁, |G (q f.1) (q f.2)| = |G f.1 f.2|) → |G e.1 e.2| ≤ |G (q e.1) (q e.2)|

theorem exists_least {s : Fin N → Fin N → Bool} (es : List (Fin N × Fin N)) {G : Fin N → Fin N → ℝ} (hG : Pat s G) :
    ∃ G', Same G G' ∧ Pat s G' ∧ Least s es G' := by
  let O : Set (Fin N → Fin N → ℝ) := {G' | ∃ q δ, Auto s q δ ∧ G' = act q (fun i => sg (δ i)) G}
  have fin : O.Finite := (Set.finite_range fun p : Equiv.Perm (Fin N) × (Fin N → Bool) => act p.1 (fun i => sg (p.2 i)) G).subset <| by
    rintro _ ⟨q, δ, -, rfl⟩; exact ⟨(q, δ), rfl⟩
  have ne : O.Nonempty := ⟨_, 1, fun _ => false, fun i j _ => by simp, rfl⟩
  obtain ⟨g, ⟨q, δ, a, rfl⟩, m⟩ := lexmin (fun (e : Fin N × Fin N) (G : Fin N → Fin N → ℝ) => |G e.1 e.2|) es O fin ne
  refine ⟨_, ⟨q, _, fun i => sg_sign _, rfl⟩, a.pat hG, fun q' δ' a' es₁ e es₂ h hf => ?_⟩
  have ab : ∀ (δ : Fin N → Bool) (q : Equiv.Perm (Fin N)) (G : Fin N → Fin N → ℝ) (i j : Fin N), |act q (fun i => sg (δ i)) G i j| = |G (q i) (q j)| := fun δ q G i j => by
    rw [act, abs_mul, abs_mul]; cases δ i <;> cases δ j <;> simp [sg]
  have := m es₁ e es₂ h (act q' (fun i => sg (δ' i)) (act q (fun i => sg (δ i)) G))
    ⟨q'.trans q, _, a.comp a', by funext i j; simp only [act, Equiv.trans_apply, ← sg_mul]; ring⟩ fun f h' => (ab _ _ _ _ _).trans (hf f h')
  exact this.trans (ab _ _ _ _ _).le

/-! ### A class with its rows -/

/-- The symmetry `(q, δ)` of the pattern that fixes the first `n` pairs of the chosen list; it gives the row: product at the pair number `n` ≤ product at its image. -/
structure OrdRow (N : ℕ) where
  n : ℕ
  q : Fin N → Fin N
  δ : Fin N → Bool

/-- a class: sign pattern, contact neighbourhoods (reference `r`, line `i` of the class is line `p i` of the reference, switched by `z i`), chosen pairs, ordering rows -/
structure Cls (N : ℕ) (ι : Type) where
  s : Fin N → Fin N → Bool
  ms : List (ι × (Fin N → Fin N) × (Fin N → Bool))
  es : List (Fin N × Fin N)
  ws : List (OrdRow N)

/-- the condition for an ordering row, a finite check -/
def OrdRow.Ok (s : Fin N → Fin N → Bool) (es : List (Fin N × Fin N)) (w : OrdRow N) : Prop :=
  w.n < es.length ∧ (∀ i j, w.q i = w.q j → i = j) ∧ (∀ i j, i ≠ j → s (w.q i) (w.q j) = (w.δ i ^^ w.δ j ^^ s i j)) ∧
    ∀ f ∈ es.take w.n, (w.q f.1 = f.1 ∧ w.q f.2 = f.2) ∨ (w.q f.1 = f.2 ∧ w.q f.2 = f.1)

instance (s : Fin N → Fin N → Bool) (es : List (Fin N × Fin N)) (w : OrdRow N) : Decidable (w.Ok s es) := by unfold OrdRow.Ok; infer_instance

/-- the ordering row holds for `G` -/
def OrdRow.Holds (es : List (Fin N × Fin N)) (w : OrdRow N) (G : Fin N → Fin N → ℝ) : Prop :=
  ∀ e, es[w.n]? = some e → |G e.1 e.2| ≤ |G (w.q e.1) (w.q e.2)|

def Cls.Ok {ι : Type} (C : Cls N ι) : Prop := (∀ w ∈ C.ws, w.Ok C.s C.es) ∧ ∀ m ∈ C.ms, ∀ i j, m.2.1 i = m.2.1 j → i = j

instance {ι : Type} (C : Cls N ι) : Decidable C.Ok := by unfold Cls.Ok; infer_instance

/-- the contact signs of a reference in the numbering of the class -/
def relS (p : Fin N → Fin N) (z : Fin N → Bool) (S : Fin N → Fin N → ℤ) : Fin N → Fin N → ℤ := fun i j => cond (z i ^^ z j) (-S (p i) (p j)) (S (p i) (p j))

/-- **What the box tree of a class proves**: there is no code with this sign pattern that satisfies the ordering rows and is outside of the contact neighbourhoods. -/
def Excl {ι : Type} (c : ℝ) (S : ι → Fin N → Fin N → ℤ) (τ : ι → ℝ) (C : Cls N ι) : Prop :=
  ∀ G, Code N c G → Pat C.s G → (∀ m ∈ C.ms, 2 * τ m.1 < gap2 c (relS m.2.1 m.2.2 (S m.1)) G) → (∀ w ∈ C.ws, w.Holds C.es G) → False

theorem gap2_act (S : Fin N → Fin N → ℤ) (G : Fin N → Fin N → ℝ) (p : Equiv.Perm (Fin N)) (z : Fin N → Bool) :
    gap2 c (relS p z S) (act p (fun i => sg (z i)) G) = gap2 c S G := by
  have : ∀ i j, |(relS p z S i j : ℝ)| * c - relS p z S i j * act p (fun i => sg (z i)) G i j = |(S (p i) (p j) : ℝ)| * c - S (p i) (p j) * G (p i) (p j) := fun i j => by
    simp only [relS, act]; cases z i <;> cases z j <;> simp [sg]
  simp only [gap2, this]
  rw [Equiv.sum_comp p fun i => ∑ j, (|(S i (p j) : ℝ)| * c - S i (p j) * G i (p j))]
  exact sum_congr rfl fun i _ => Equiv.sum_comp p fun j => |(S i j : ℝ)| * c - S i j * G i j

theorem Excl.near {ι : Type} {S : ι → Fin N → Fin N → ℤ} {τ : ι → ℝ} {C : Cls N ι} (h : Excl c S τ C) (ok : C.Ok) {G : Fin N → Fin N → ℝ} (hG : Code N c G) (hs : Pat C.s G) :
    ∃ G' r, Same G G' ∧ gap2 c (S r) G' ≤ 2 * τ r := by
  obtain ⟨G₁, e₁, p₁, l₁⟩ := exists_least C.es hs
  have g₁ := hG.same e₁
  have hw : ∀ w ∈ C.ws, w.Holds C.es G₁ := fun w hw e he => by
    obtain ⟨-, inj, aut, fx⟩ := ok.1 w hw
    obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 he
    refine l₁ (Equiv.ofBijective w.q (Finite.injective_iff_bijective.1 fun i j => inj i j)) w.δ aut (C.es.take w.n) _ (C.es.drop (w.n + 1)) (by simp) fun f hf => ?_
    simp only [Equiv.ofBijective_apply]
    rcases fx f hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, g₁.symm]
  by_contra no
  refine h G₁ g₁ p₁ (fun m hm => ?_) hw
  by_contra hc
  let p := Equiv.ofBijective m.2.1 (Finite.injective_iff_bijective.1 fun i j => ok.2 m hm i j)
  obtain ⟨G₂, hG₂⟩ : ∃ G₂, G₁ = act p (fun i => sg (m.2.2 i)) G₂ := by
    refine ⟨act p.symm (fun i => sg (m.2.2 (p.symm i))) G₁, ?_⟩
    funext i j; simp only [act, Equiv.symm_apply_apply]
    cases m.2.2 i <;> cases m.2.2 j <;> simp [sg]
  refine no ⟨G₂, m.1, e₁.trans (Same.symm ⟨p, _, fun i => sg_sign _, hG₂⟩), ?_⟩
  rw [← gap2_act (S m.1) G₂ p m.2.2, ← hG₂]; exact not_lt.1 hc

/-- **Search**: the cover of the sign patterns and one tree per class -/
theorem noOther_of {ι : Type} {S : ι → Fin N → Fin N → ℤ} {τ : ι → ℝ} {K : ℕ} {rep : ℕ → Fin N → Fin N → Bool} (hc : Cover N K rep)
    (h : ∀ k < K, ∃ C : Cls N ι, C.s = rep k ∧ C.Ok ∧ Excl c S τ C) : NoOther c S τ := by
  intro G hG
  obtain ⟨k, hk, G', e, p⟩ := hc.code hG
  obtain ⟨C, hs, ok, h⟩ := h k hk
  obtain ⟨G'', r, e', h'⟩ := h.near ok (hG.same e) (hs ▸ p)
  exact ⟨G'', r, e.trans e', h'⟩

/-- a class without rows -/
theorem excl_plain {ι : Type} {S : ι → Fin N → Fin N → ℤ} {τ : ι → ℝ} {s : Fin N → Fin N → Bool} (h : ∀ G, Code N c G → ¬ Pat s G) :
    ∃ C : Cls N ι, C.s = s ∧ C.Ok ∧ Excl c S τ C :=
  ⟨⟨s, [], [], []⟩, rfl, ⟨by simp, by simp⟩, fun G hG p _ _ => h G hG p⟩

end LinesR4
