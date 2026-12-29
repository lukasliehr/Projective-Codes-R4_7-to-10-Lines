import CAP.Core.Packed

/-!
# The checker for the box trees

Let `X = a • Gram` be a multiple of the Gram matrix of `N` lines in `ℝ⁴`, with `a = A / M` and `M = 4 ^ f`, and `X i j = ± x i j` with `0 ≤ x i j ≤ 1` and given signs. A tree bisects the box of the
numbers `x i j`. A leaf excludes its box by the inequality `|X - t - C|² ≥ (N - 4) t²` with `C = Rᵀ R / M`, by `tr (D X) ≥ 0` with `D = Vᵀ V / M`, and by the additional rows `∑ h x ≤ b`,
`h ∈ {-1, 0, 1}`, with multipliers `y`.

All vectors are packed numbers (`CAP.slot`). `W = 3 (f + 2)` bits hold an entry of `C` or `D`; the entry `(i, j)` stands in the slot `i + (N + 1) j`. The entries of `R`, `V` are stored with the offset
`o = 2 ^ (f + 1)`, those of `C`, `D` with the offset `H = 2 ^ (2 f + 6)`. The edges `i < j` are numbered lexicographically. The box has 16 bits for each edge: the lower end in 8 bits and the upper end
in 8 bits, in units of `2 ^ (-g)`. This module does not import Mathlib.
-/

namespace LinesR4.Tree
open CAP

/-- a binary tree of boxes: bisection of an edge, or a leaf with its packed data -/
inductive T where
  | leaf (z : Nat)
  | node (e : Nat) (l r : T)

/-- the constants of a case; all of them are functions of `N, f, g, A` (`mkPar`) -/
structure Par where
  N : Nat
  f : Nat
  g : Nat
  A : Nat
  W : Nat
  o : Nat
  H : Nat
  /-- `2 ^ (2 f - g)` -/
  ka : Nat
  /-- step between two rows of `R` or `V` -/
  st : Nat
  J1 : Nat
  J2 : Nat
  J3o : Nat
  HJ : Nat
  Tm : Nat
  Mb : Nat
  Mq : Nat
  /-- `H² + Ks`. The term of an edge is `Ks + (true value)`, or more if the subtraction in `edgE` is cut off at 0; so `Ks` matters for the strength of the test and never for its truth -/
  Bg : Nat
  Ks : Nat
  /-- the bit positions of the diagonal and of the edges -/
  dia : List Nat
  eds : List Nat

def mkPar (N f g A : Nat) : Par :=
  let W := 3 * (f + 2); let o := 2 ^ (f + 1); let H := 2 ^ (2 * f + 6); let J1 := ones W N; let J2 := ones (W * (N + 1)) N
  { N := N, f := f, g := g, A := A, W := W, o := o, H := H, ka := 2 ^ (2 * f - g), st := 10 * (f + 2), J1 := J1, J2 := J2, J3o := o * o * (J1 * J2), HJ := H * (J1 * J2),
    Tm := ones (W * N) N, Mb := (2 ^ (f + 2) - 1) * J1, Mq := (2 ^ W - 1) * J2, Bg := H * H + 2 ^ (4 * f + 10), Ks := 2 ^ (4 * f + 10),
    dia := (List.range N).map fun i => W * (i * (N + 2)),
    eds := (List.range N).flatMap fun i => ((List.range N).filter (i < ·)).map fun j => W * (i + (N + 1) * j) }

section
variable (P : Par)

/-- one more row `p`: `acc + (p - o J1) (q - o J2)`, where `q` has the entries of `p` in steps of `N + 1` slots -/
def rowG (acc p : Nat) : Nat :=
  let q := Nat.land (Nat.mul p P.Tm) P.Mq
  Nat.sub (Nat.add (Nat.add acc (Nat.mul p q)) P.J3o) (Nat.mul P.o (Nat.add (Nat.mul P.J1 q) (Nat.mul P.J2 p)))

/-- `H + ∑ r i r j` over `n` rows, packed: row `k` stands in `z` from bit `off + k * st` on -/
noncomputable def gramK (z n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun _ ih off acc => ih (Nat.add off P.st) (rowG P acc (Nat.land (Nat.shiftRight z off) P.Mb))) n

/-- one entry of the diagonal: `(a - t - C i i)² + 2 a (H + D i i)` -/
def diaE (t c d : Nat) : Nat :=
  let b := Nat.add t c
  let a := Nat.add P.A P.H
  Nat.add (Nat.pow (Nat.add (Nat.sub b a) (Nat.sub a b)) 2) (Nat.mul (Nat.mul 2 P.A) d)

/-- the diagonal -/
noncomputable def diaK (mW t zc zd : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun n _ ih => Nat.add (diaE P t (Nat.land (Nat.shiftRight zc n) mW) (Nat.land (Nat.shiftRight zd n) mW)) ih) l

/-- one edge: `u` is the entry of `D` and `v` that of `C` for the sign `+`, exchanged for the sign `-`; `c` is the entry of `C`, all with the offset `H`; `x` lies between `lo` and `hi`, `h = ∑ y (h + 1)`, `ys = ∑ y` -/
def edgE (ys c u v lo hi h : Nat) : Nat :=
  let p := Nat.add (Nat.add (Nat.mul P.ka (Nat.add lo hi)) (Nat.mul 2 u)) ys
  let q := Nat.add h (Nat.mul 2 v)
  Nat.sub (Nat.add (Nat.add P.Bg (Nat.mul c c)) (Nat.mul P.ka (Nat.mul (Nat.sub p q) hi)))
    (Nat.add (Nat.mul (Nat.mul 2 P.H) c) (Nat.mul P.ka (Nat.add (Nat.mul (Nat.sub q p) lo) (Nat.mul P.ka (Nat.mul lo hi)))))

/-- the edges -/
noncomputable def edgK (ys mW zc zd : Nat) (l : List Nat) : Nat → Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0)
    (fun n _ ih sg box L =>
      let c := Nat.land (Nat.shiftRight zc n) mW
      let d := Nat.land (Nat.shiftRight zd n) mW
      let F := fun u v => edgE P ys c u v (Nat.land box 255) (Nat.land (Nat.shiftRight box 8) 255) (Nat.land L 18446744073709551615)
      Nat.add (Bool.rec (motive := fun _ => Nat) (F d c) (F c d) (Nat.beq (Nat.land sg 1) 1)) (ih (Nat.shiftRight sg 1) (Nat.shiftRight box 16) (Nat.shiftRight L 64)))
    l

/-- the rows: from bit `off` of `z` on, 48 bits for each multiplier; continues with the packed `∑ y (h + 1)`, with `∑ y b` and with `∑ y` -/
noncomputable def rowK (z : Nat) (F : Nat → Nat → Nat → Nat → Bool) (l : List (Nat × Nat)) : Nat → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) F
    (fun r _ ih off L b ys =>
      let y := Nat.land (Nat.shiftRight z off) 281474976710655
      ih (Nat.add off 48) (Nat.add L (Nat.mul y r.1)) (Nat.add b (Nat.mul y r.2)) (Nat.add ys y))
    l

/-- the inequality of a leaf: `t`, the packed matrices `C`, `D`, `L = ∑ y (h + 1)`, `b = ∑ y b`, `ys = ∑ y` -/
noncomputable def ineqK (sg box t zc zd L b ys : Nat) : Bool :=
  let mW := mask P.W
  Nat.blt (Nat.add (diaK P mW t zc zd P.dia) (Nat.mul 2 (Nat.add (edgK P ys mW zc zd P.eds sg box L) b)))
    (Nat.add (Nat.mul (Nat.sub P.N 4) (Nat.mul t t)) (Nat.mul 2 (Nat.add (Nat.mul (Nat.mul P.A P.H) P.N) (Nat.mul (List.length P.eds) P.Ks))))

/-- the leaf: 4 bits number of rows of `R`, 4 bits number of rows of `V`, 48 bits `t`, the multipliers, the rows of `R`, the rows of `V` -/
noncomputable def leafK (sg : Nat) (rows : List (Nat × Nat)) (box z : Nat) : Bool :=
  rowK z (fun off L b ys =>
    let nR := Nat.land z 15
    ineqK P sg box (Nat.land (Nat.shiftRight z 8) 281474976710655) (gramK P z nR off P.HJ)
      (gramK P z (Nat.land (Nat.shiftRight z 4) 15) (Nat.add off (Nat.mul P.st nR)) P.HJ) L b ys)
    rows 56 0 0 0

/-- the tree -/
noncomputable def treeK (sg : Nat) (rows : List (Nat × Nat)) (t : T) : Nat → Bool :=
  T.rec (motive := fun _ => Nat → Bool) (fun z box => leafK P sg rows box z)
    (fun e _ _ ihl ihr box =>
      let v := Nat.land (Nat.shiftRight box (Nat.mul 16 e)) 65535
      let m := Nat.div (Nat.add (Nat.land v 255) (Nat.shiftRight v 8)) 2
      Bool.rec (motive := fun _ => Bool) false
        (ihr (Nat.xor box (Nat.shiftLeft (Nat.xor v (Nat.add m (Nat.shiftLeft (Nat.shiftRight v 8) 8))) (Nat.mul 16 e))))
        (ihl (Nat.xor box (Nat.shiftLeft (Nat.xor v (Nat.add (Nat.land v 255) (Nat.shiftLeft m 8))) (Nat.mul 16 e)))))
    t
end

/-- the rows of a class: `(h, b)` with `h = ∑ (h e + 1) 2 ^ (64 e)`, every `h e + 1 ≤ 3` -/
def rowsOk (E : Nat) (rows : List (Nat × Nat)) : Bool :=
  Nat.ble rows.length 1024 && rows.all fun r => Nat.beq (Nat.land r.1 (3 * ones 64 E)) r.1

/-- the unit cube -/
def box0 (P : Par) : Nat := 2 ^ (P.g + 8) * ones 16 P.eds.length

/-- the test of a class -/
noncomputable def classK (P : Par) (sg : Nat) (rows : List (Nat × Nat)) (t : T) : Bool :=
  rowsOk P.eds.length rows && treeK P sg rows t (box0 P)

end LinesR4.Tree
