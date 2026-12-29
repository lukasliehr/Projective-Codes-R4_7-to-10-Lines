/-!
# The checker for the sign classes

The signs of the inner products of `n` lines form a complete graph with signs at its edges, and a change of the sign of one vector changes all signs at one vertex. This module contains the
checker of the classification up to numbering and these changes, for `n + 1` vertices from the one for `n` vertices. The bit at the edge `(i, j)`, `i < j`, is set for a negative sign. A number in
the calculation is a vector of truth values, one for each way to add a vertex to a class. The stored data are one permutation of the vertices for each of them, in four bits per vertex.
-/

namespace LinesR4.Signs
noncomputable section

def low (w : Nat) := Nat.sub (Nat.shiftLeft 1 w) 1
def width (n : Nat) := n * (n - 1) / 2
def edge (n i j : Nat) := i * (2 * n - i - 1) / 2 + (j - i - 1)
def slot (w x k : Nat) := Nat.land (Nat.shiftRight x (Nat.mul w k)) (low w)
def entry (n masks k : Nat) := slot (width n) masks k
def rep (n masks k : Nat) (i j : Fin n) : Bool :=
  (entry n masks k).testBit (edge n (min i.val j.val) (max i.val j.val))

def someBit (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i z => Nat.lor (f i) z) n
def everyBit (u n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) u (fun i z => Nat.land (f i) z) n
def tile (w k : Nat) (f : Nat → Nat) : Nat :=
  someBit k fun i => Nat.shiftLeft (Nat.land (f i) (low w)) (Nat.mul w i)
def fill (u x e : Nat) : Nat :=
  Nat.mul u (Nat.land (Nat.shiftRight x e) 1)

/-- m old vertices. Each old class has w extensions, one for every vector
of signs at vertices 1 through m-1. The edge (0,m) is positive. -/
def source (m w count masks i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  if i = j then 0
  else if b = m then
    if a = 0 then 0
    else tile w count fun _ => tile 1 w fun r => fill 1 r (a-1)
  else tile w count fun k => fill (low w) (entry m masks k) (edge m a b)

abbrev Grid := Nat → Nat → Nat
def permBits (len hints i a : Nat) : Nat :=
  everyBit (low len) 4 fun d =>
    Nat.xor (slot len hints (4*i+d)) (fill (low len) (a ^^^ 15) d)

def distinct (n : Nat) (P : Grid) : Nat :=
  someBit n fun a => someBit n fun j => someBit j fun i =>
    Nat.land (P i a) (P j a)
def goodPerm (u n : Nat) (P : Grid) : Bool :=
  Nat.beq (everyBit u n fun i => someBit n (P i)) u &&
    Nat.beq (distinct n P) 0 && Nat.beq (distinct n (fun i j => P j i)) 0

def move (n : Nat) (P X : Grid) (i j : Nat) : Nat :=
  someBit n fun a => Nat.land (P i a) (someBit n fun b => Nat.land (P j b) (X a b))
def orient (X : Grid) (i j : Nat) : Nat :=
  Nat.xor (Nat.xor (X 0 i) (X 0 j)) (X i j)

def agree (u x word e : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.xor u x) x
    (Nat.beq (Nat.land (Nat.shiftRight word e) 1) 1)

def hit (u n : Nat) (X : Grid) (word : Nat) : Nat :=
  everyBit u n fun j => everyBit u j fun i =>
    agree u (X i j) word (edge n i j)

def check (m count masks num out hints : Nat) : Bool :=
  let n := m + 1
  let w := 2^(m-1)
  let len := w * count
  let u := low len
  let P := permBits len hints
  let X := orient (move n P (source m w count masks))
  goodPerm u n P &&
    Nat.beq (someBit num fun k => hit u n X (entry n out k)) u

end
end LinesR4.Signs
