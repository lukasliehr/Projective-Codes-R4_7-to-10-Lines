import LinesR4.TreeChecker
import LinesR4.SignsChecker
import CAP.Core.Force

/-!
# Many sign classes in one evaluation, and large trees in parts

`listK` checks the trees of consecutive sign classes, and `Done` says that a sign class is excluded by a tree. A large tree is checked in several parts, and `treeK_node` puts two of them together. This
module does not import Mathlib.
-/

namespace LinesR4.Tree
open CAP

theorem frc_eq {α : Type} (v : Nat) (F : Nat → α) : frcN v F = F v := by cases v <;> rfl

/-- the classes `k, k + 1, …` with the trees of the list -/
noncomputable def listK (P : Par) (N masks : Nat) (rowsOf : Nat → List (Nat × Nat)) (ts : List T) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun t _ ih k => Bool.rec (motive := fun _ => Bool) false (ih (Nat.succ k)) (frcN k fun k => frcN (Signs.entry N masks k) fun sg => classK P sg (rowsOf k) t)) ts

/-- the class number `k` is excluded by a tree -/
def Done (P : Par) (N masks : Nat) (rowsOf : Nat → List (Nat × Nat)) (k : Nat) : Prop := ∃ t, classK P (Signs.entry N masks k) (rowsOf k) t = true

theorem listK_done {P : Par} {N masks : Nat} {rowsOf : Nat → List (Nat × Nat)} : ∀ {ts : List T} {k : Nat}, listK P N masks rowsOf ts k = true →
    ∀ i, k ≤ i → i < k + ts.length → Done P N masks rowsOf i
  | [], k, _, i, h1, h2 => absurd h2 (Nat.not_lt.2 h1)
  | t :: ts, k, h, i, h1, h2 => by
    have h' : Bool.rec (motive := fun _ => Bool) false (listK P N masks rowsOf ts (Nat.succ k)) (classK P (Signs.entry N masks k) (rowsOf k) t) = true := by
      rw [listK] at h; simp only [frc_eq] at h; exact h
    cases e : classK P (Signs.entry N masks k) (rowsOf k) t with
    | false => rw [e] at h'; exact absurd (show false = true from h') (by decide)
    | true =>
      rw [e] at h'
      rcases Nat.eq_or_lt_of_le h1 with g | g
      · subst g; exact ⟨t, e⟩
      · exact listK_done h' i g (by rw [List.length_cons] at h2; omega)

/-- the lower half of the box at the edge `e` -/
def boxL (e box : Nat) : Nat :=
  let v := Nat.land (Nat.shiftRight box (Nat.mul 16 e)) 65535
  let m := Nat.div (Nat.add (Nat.land v 255) (Nat.shiftRight v 8)) 2
  Nat.xor box (Nat.shiftLeft (Nat.xor v (Nat.add (Nat.land v 255) (Nat.shiftLeft m 8))) (Nat.mul 16 e))

/-- the upper half of the box at the edge `e` -/
def boxR (e box : Nat) : Nat :=
  let v := Nat.land (Nat.shiftRight box (Nat.mul 16 e)) 65535
  let m := Nat.div (Nat.add (Nat.land v 255) (Nat.shiftRight v 8)) 2
  Nat.xor box (Nat.shiftLeft (Nat.xor v (Nat.add m (Nat.shiftLeft (Nat.shiftRight v 8) 8))) (Nat.mul 16 e))

/-- a tree from its two halves -/
theorem treeK_node {P : Par} {sg : Nat} {rows : List (Nat × Nat)} {e : Nat} {l r : T} {box bl br : Nat} (h1 : boxL e box = bl) (h2 : boxR e box = br)
    (hl : treeK P sg rows l bl = true) (hr : treeK P sg rows r br = true) : treeK P sg rows (.node e l r) box = true := by
  subst h1 h2
  show Bool.rec (motive := fun _ => Bool) false (treeK P sg rows r (boxR e box)) (treeK P sg rows l (boxL e box)) = true
  rw [hl]; exact hr

theorem done_of {P : Par} {N masks : Nat} {rowsOf : Nat → List (Nat × Nat)} {k sg box : Nat} {rows : List (Nat × Nat)} {t : T} (h1 : Signs.entry N masks k = sg) (h2 : rowsOf k = rows)
    (h3 : rowsOk P.eds.length rows = true) (h4 : box0 P = box) (h : treeK P sg rows t box = true) : Done P N masks rowsOf k := by
  subst h1 h2 h4; exact ⟨t, by rw [classK, h3, h]; rfl⟩

end LinesR4.Tree
