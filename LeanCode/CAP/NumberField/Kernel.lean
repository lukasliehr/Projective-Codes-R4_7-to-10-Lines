module

public import CAP.Core.Packed

/-!
# E4, number fields: the checker for `ℤ[√d]` (`Init` only)

**Statement.** Let real numbers be given by a program whose instructions are integers, the number
`√d`, sums, differences and products. Then each claimed register is zero, positive or negative,
as claimed. All numbers of such a program lie in `ℤ[√d]`; numbers of `ℚ(√d)` are multiplied by a
common denominator beforehand.

**Numbers.** A register is a quadruple of natural numbers `(ap, an, bp, bn)` and stands for
`(ap - an) + (bp - bn) * √d`. After every instruction the two pairs are reduced by truncated
subtractions, such that one number of each pair vanishes. The arithmetic is exact: there is no
rounding and no witness.

**Signs.** For a reduced quadruple, `(ap - an) + (bp - bn) * √d > 0` holds if and only if
`an ^ 2 + d * bn ^ 2 < ap ^ 2 + d * bp ^ 2`. Hence a sign is decided by one comparison of natural
numbers.

**Data.** The registers are one packed number with four slots of width `W` for each register. A
claim is a pair `(i, kind)` with `kind = 0` for zero, `1` for positive and `2` for negative.
-/

@[expose] public section

namespace CAP.NumberField

/-- An instruction defines the next register. -/
inductive Instr where
  /-- the integer `n` -/
  | int (n : Nat)
  /-- the number `√d` -/
  | rt
  /-- the sum of two registers -/
  | add (i j : Nat)
  /-- the difference of two registers -/
  | sub (i j : Nat)
  /-- the product of two registers -/
  | mul (i j : Nat)

/-- A number of `ℤ[√d]`: `(ap - an) + (bp - bn) * √d`. -/
abbrev Quad := Nat × Nat × Nat × Nat

/-- The reduction of the two pairs by truncated subtractions. -/
def red (x : Quad) : Quad :=
  (Nat.sub x.1 x.2.1, Nat.sub x.2.1 x.1, Nat.sub x.2.2.1 x.2.2.2, Nat.sub x.2.2.2 x.2.2.1)

/-- The sum. -/
def addQ (x y : Quad) : Quad :=
  red (Nat.add x.1 y.1, Nat.add x.2.1 y.2.1, Nat.add x.2.2.1 y.2.2.1, Nat.add x.2.2.2 y.2.2.2)

/-- The difference. -/
def subQ (x y : Quad) : Quad :=
  red (Nat.add x.1 y.2.1, Nat.add x.2.1 y.1, Nat.add x.2.2.1 y.2.2.2, Nat.add x.2.2.2 y.2.2.1)

/-- The product: `(A₁ + B₁ √d) (A₂ + B₂ √d) = (A₁ A₂ + d B₁ B₂) + (A₁ B₂ + B₁ A₂) √d`. -/
def mulQ (d : Nat) (x y : Quad) : Quad :=
  red
    (Nat.add (Nat.add (Nat.mul x.1 y.1) (Nat.mul x.2.1 y.2.1))
        (Nat.mul d (Nat.add (Nat.mul x.2.2.1 y.2.2.1) (Nat.mul x.2.2.2 y.2.2.2))),
      Nat.add (Nat.add (Nat.mul x.1 y.2.1) (Nat.mul x.2.1 y.1))
        (Nat.mul d (Nat.add (Nat.mul x.2.2.1 y.2.2.2) (Nat.mul x.2.2.2 y.2.2.1))),
      Nat.add (Nat.add (Nat.mul x.1 y.2.2.1) (Nat.mul x.2.1 y.2.2.2))
        (Nat.add (Nat.mul x.2.2.1 y.1) (Nat.mul x.2.2.2 y.2.1)),
      Nat.add (Nat.add (Nat.mul x.1 y.2.2.2) (Nat.mul x.2.1 y.2.2.1))
        (Nat.add (Nat.mul x.2.2.1 y.2.1) (Nat.mul x.2.2.2 y.1)))

/-- Register `i` of the packed registers `R`. -/
def rdQ (W R i : Nat) : Quad :=
  (slot W R (Nat.mul 4 i), slot W R (Nat.add (Nat.mul 4 i) 1), slot W R (Nat.add (Nat.mul 4 i) 2),
    slot W R (Nat.add (Nat.mul 4 i) 3))

/-- The four slots of a register as one number. -/
def packQ (W : Nat) (x : Quad) : Nat :=
  Nat.add x.1 (Nat.shiftLeft (Nat.add x.2.1 (Nat.shiftLeft (Nat.add x.2.2.1 (Nat.shiftLeft x.2.2.2 W)) W)) W)

/-- The number that an instruction defines, and the test of its indices. -/
noncomputable def step (d W R k : Nat) (ins : Instr) : Quad × Bool :=
  Instr.rec (motive := fun _ => Quad × Bool)
    (fun n => ((n, 0, 0, 0), true))
    ((0, 0, 1, 0), true)
    (fun i j => (addQ (rdQ W R i) (rdQ W R j), Nat.blt i k && Nat.blt j k))
    (fun i j => (subQ (rdQ W R i) (rdQ W R j), Nat.blt i k && Nat.blt j k))
    (fun i j => (mulQ d (rdQ W R i) (rdQ W R j), Nat.blt i k && Nat.blt j k))
    ins

/-- The loop over the instructions. A new register is stored if its indices are valid and its four
numbers fit into a slot. At the end the test `fin` is applied to the registers. -/
noncomputable def run (d W : Nat) (fin : Nat → Nat → Bool) : List Instr → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool)
    (fun R k => fin R k)
    (fun ins _ ih R k =>
      Bool.rec (motive := fun _ => Bool) false
        (ih (Nat.add R (Nat.shiftLeft (packQ W (step d W R k ins).1) (Nat.mul (Nat.mul 4 W) k))) (Nat.succ k))
        ((step d W R k ins).2 &&
          Nat.beq (Nat.shiftRight (Nat.lor (Nat.lor (step d W R k ins).1.1 (step d W R k ins).1.2.1)
            (Nat.lor (step d W R k ins).1.2.2.1 (step d W R k ins).1.2.2.2)) W) 0))

/-- `(ap - an) + (bp - bn) * √d > 0` for a reduced quadruple. -/
def posQ (d : Nat) (x : Quad) : Bool :=
  Nat.blt (Nat.add (Nat.mul x.2.1 x.2.1) (Nat.mul d (Nat.mul x.2.2.2 x.2.2.2)))
    (Nat.add (Nat.mul x.1 x.1) (Nat.mul d (Nat.mul x.2.2.1 x.2.2.1)))

/-- The test of a claim of the kind `kind` for the quadruple `x`. -/
noncomputable def claimOk (d : Nat) (x : Quad) (kind : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool)
    (Nat.beq x.1 x.2.1 && Nat.beq x.2.2.1 x.2.2.2)
    (fun k _ => Nat.rec (motive := fun _ => Bool)
      (posQ d (red x))
      (fun _ _ => posQ d (red (x.2.1, x.1, x.2.2.2, x.2.2.1))) k)
    kind

/-- The claims `(i, kind)`. -/
noncomputable def claimsOk (d W R k : Nat) : List (Nat × Nat) → Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun c _ ih => Nat.blt c.1 k && claimOk d (rdQ W R c.1) c.2 && ih)

/-- The checker of E4 for `ℤ[√d]`. -/
noncomputable def check (d W : Nat) (prog : List Instr) (claims : List (Nat × Nat)) : Bool :=
  run d W (fun R k => claimsOk d W R k claims) prog 0 0

end CAP.NumberField
