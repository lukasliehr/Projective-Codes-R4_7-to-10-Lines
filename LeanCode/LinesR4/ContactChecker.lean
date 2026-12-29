import CAP.NumberField.Kernel
import CAP.PSD.Gram

/-!
# The checker of the contact test

A certificate consists of integer matrices and one positive number for each contact. The checker computes from them the coefficients of the quadratic form of `LinesR4.ContactForm`, which are numbers of
`ℤ[√d]`, and tests that it is positive definite: with `CAP.PSD.check` at two rational numbers below and above `√d`. A number of `ℤ[√d]` is a quadruple of natural numbers `(a⁺, a⁻, b⁺, b⁻)`
(`CAP.NumberField.Quad`). The tables are lists of quadruples whose entries are numerals, so that the kernel evaluates every entry once. This module does not import Mathlib.
-/

namespace LinesR4.LocalK
open CAP CAP.NumberField CAP.PSD

/-- `F x` with the entries of `x` as numerals -/
noncomputable def frcQ (x : Quad) (F : Quad → Bool) : Bool :=
  frcP x.1 fun a => frcP x.2.1 fun b => frcP x.2.2.1 fun c => frcP x.2.2.2 fun e => F (a, b, c, e)

/-- `k [f 0, …, f (n - 1)]` where `g i` gives `f i` to its continuation -/
noncomputable def mkC {β : Type} (n : Nat) (g : Nat → (β → Bool) → Bool) (k : List β → Bool) : Bool :=
  Nat.rec (motive := fun _ => List β → Bool) k (fun i ih l => g i fun x => ih (x :: l)) n []

/-- entry `i` of a list -/
noncomputable def nth {β : Type} (o : β) (l : List β) (i : Nat) : β :=
  Nat.rec (motive := fun _ => List β → β) (fun l => List.rec (motive := fun _ => β) o (fun a _ _ => a) l)
    (fun _ ih l => List.rec (motive := fun _ => β) o (fun _ t _ => ih t) l) i l

def zQ : Quad := (0, 0, 0, 0)

/-- `x + a b` without reduction -/
def mac (d : Nat) (x a b : Quad) : Quad :=
  (Nat.add x.1 (Nat.add (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2.1 b.2.1)) (Nat.mul d (Nat.add (Nat.mul a.2.2.1 b.2.2.1) (Nat.mul a.2.2.2 b.2.2.2)))),
    Nat.add x.2.1 (Nat.add (Nat.add (Nat.mul a.1 b.2.1) (Nat.mul a.2.1 b.1)) (Nat.mul d (Nat.add (Nat.mul a.2.2.1 b.2.2.2) (Nat.mul a.2.2.2 b.2.2.1)))),
    Nat.add x.2.2.1 (Nat.add (Nat.add (Nat.mul a.1 b.2.2.1) (Nat.mul a.2.1 b.2.2.2)) (Nat.add (Nat.mul a.2.2.1 b.1) (Nat.mul a.2.2.2 b.2.1))),
    Nat.add x.2.2.2 (Nat.add (Nat.add (Nat.mul a.1 b.2.2.2) (Nat.mul a.2.1 b.2.2.1)) (Nat.add (Nat.mul a.2.2.1 b.2.1) (Nat.mul a.2.2.2 b.1))))

/-- `F (acc + ∑ a b)` over two lists -/
noncomputable def dotC (d : Nat) (F : Quad → Bool) : List Quad → List Quad → Quad → Bool :=
  List.rec (motive := fun _ => List Quad → Quad → Bool) (fun _ acc => frcQ (red acc) F)
    (fun a _ ih m acc => List.rec (motive := fun _ => Bool) (frcQ (red acc) F) (fun b m' _ => frcQ (mac d acc a b) fun acc' => ih m' acc') m)

/-- the integer in slot `i` of `T`, stored with the offset `2 ^ (w - 1)` -/
def sg (w T i : Nat) : Quad := (Nat.sub (slot w T i) (Nat.shiftLeft 1 (Nat.sub w 1)), Nat.sub (Nat.shiftLeft 1 (Nat.sub w 1)) (slot w T i), 0, 0)

/-- the number `a + b √d` in the slots `2 i`, `2 i + 1` -/
def sq (w T i : Nat) : Quad :=
  (Nat.sub (slot w T (Nat.mul 2 i)) (Nat.shiftLeft 1 (Nat.sub w 1)), Nat.sub (Nat.shiftLeft 1 (Nat.sub w 1)) (slot w T (Nat.mul 2 i)),
    Nat.sub (slot w T (Nat.succ (Nat.mul 2 i))) (Nat.shiftLeft 1 (Nat.sub w 1)), Nat.sub (Nat.shiftLeft 1 (Nat.sub w 1)) (slot w T (Nat.succ (Nat.mul 2 i))))

/-- the place of the entry `(i, j)` of a symmetric matrix of order `n`: that of `(min, max)` -/
noncomputable def sx (n i j : Nat) : Nat := Bool.rec (Nat.add (Nat.mul n j) i) (Nat.add (Nat.mul n i) j) (Nat.ble i j)

/-! ## Positive definite matrices over `ℤ[√d]` -/

/-- witness: `p1 / q < √d < p2 / q`, parameters and Cholesky factors at the two ends -/
structure Wit where
  q : Nat
  p1 : Nat
  p2 : Nat
  P1 : Params
  P2 : Params
  c1 : Nat
  c2 : Nat

/-- twice (on the diagonal once) `q a + p b`, with the offset `h` -/
noncomputable def encA (h q p : Nat) (dg : Bool) (x : Quad) : Nat :=
  Nat.add h (Bool.rec (Nat.mul 2 (Nat.add (Nat.mul q x.1) (Nat.mul p x.2.2.1))) (Nat.add (Nat.mul q x.1) (Nat.mul p x.2.2.1)) dg)
noncomputable def encB (q p : Nat) (dg : Bool) (x : Quad) : Nat :=
  Bool.rec (Nat.mul 2 (Nat.add (Nat.mul q x.2.1) (Nat.mul p x.2.2.2))) (Nat.add (Nat.mul q x.2.1) (Nat.mul p x.2.2.2)) dg

/-- the packed upper triangle of the matrix `f` at `√d = p / q`, given to `k`, if all entries fit -/
noncomputable def tri (w h q p n : Nat) (f : Nat → Nat → Quad) (k : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) k
    (fun i ih R => Nat.rec (motive := fun _ => Nat → Bool) ih
      (fun s ih' R' => frcQ (f i (Nat.add i s)) fun x => frcP (encA h q p (Nat.beq s 0) x) fun A => frcP (encB q p (Nat.beq s 0) x) fun B =>
        Bool.rec false (frcP (Nat.add (Nat.sub A B) (Nat.shiftLeft R' w)) ih') (Nat.ble B A && Nat.blt (Nat.sub A B) (Nat.shiftLeft 1 w))) (Nat.sub n i) R) n 0

/-- `f i j`, `i ≤ j < n`, is the upper triangle of a positive definite matrix -/
noncomputable def pd (d n : Nat) (W : Wit) (f : Nat → Nat → Quad) : Bool :=
  Nat.beq W.P1.n n && (Nat.beq W.P2.n n && (Nat.blt 0 W.q && (Nat.ble (Nat.mul W.p1 W.p1) (Nat.mul d (Nat.mul W.q W.q)) && (Nat.ble (Nat.mul d (Nat.mul W.q W.q)) (Nat.mul W.p2 W.p2) &&
    (tri W.P1.w (Nat.shiftLeft 1 (Nat.sub W.P1.a 1)) W.q W.p1 n f (fun R => check W.P1 R W.c1) &&
      tri W.P2.w (Nat.shiftLeft 1 (Nat.sub W.P2.a 1)) W.q W.p2 n f (fun R => check W.P2 R W.c2))))))

/-! ## The certificate -/

structure Cert where
  d : Nat
  /-- lines -/
  n : Nat
  /-- columns of `B` -/
  k : Nat
  /-- pairs of columns of `B` -/
  m : Nat
  /-- pairs of lines -/
  h : Nat
  /-- slot width of all integer tables -/
  w : Nat
  /-- scale of `M`, `L`, `A`, `C`, `D` -/
  S : Nat
  /-- `B / z` in the text -/
  z : Nat
  /-- `τ = τn / τd` -/
  τn : Nat
  τd : Nat
  M : Nat
  L : Nat
  B : Nat
  C : Nat
  D : Nat
  /-- the columns `i_a < j_a` of the pair `a` -/
  ca : Nat
  cb : Nat
  /-- the lines of the pair `e` (4 bits) -/
  fs : Nat
  sn : Nat
  /-- signs `1 + t` of the pairs, `t = - S` (4 bits) -/
  t : Nat
  /-- the number of the matrix `A` of the pair `e`, `0` for `A = 0` (8 bits) -/
  ty : Nat
  /-- the matrices `A` with their witnesses -/
  As : List (Nat × Wit)
  /-- coordinates `X` of the reference, `G = X diag(E / g) Xᵀ`, `E J = γ g` -/
  X : Nat
  E : Nat
  J : Nat
  /-- `g = u v` -/
  u : Nat
  v : Nat
  γ : Nat
  /-- the Gram matrix of the reference times `v` -/
  G : Nat
  wP : Wit
  wM : Wit
  wX : Wit
  wD : Wit
  wF : Wit

noncomputable section
variable (c : Cert)

def Cert.Mq (i j : Nat) : Quad := sg c.w c.M (sx c.n i j)
def Cert.Lq (i j : Nat) : Quad := sg c.w c.L (sx c.k i j)
def Cert.Bq (p i : Nat) : Quad := sq c.w c.B (Nat.add (Nat.mul c.k p) i)
def Cert.Dq (i j : Nat) : Quad := sg c.w c.D (sx c.m i j)
def Cert.Cq (e f : Nat) : Quad := (slot c.w c.C (sx c.h e f), 0, 0, 0)
def Cert.tq (e : Nat) : Quad := (Nat.sub (slot 4 c.t e) 1, Nat.sub 1 (slot 4 c.t e), 0, 0)
def Cert.Xq (p j : Nat) : Quad := sq c.w c.X (Nat.add (Nat.mul 4 p) j)
/-- the matrix `L - A` of type `u` -/
def Cert.Hq (A : Nat) (i j : Nat) : Quad := subQ (c.Lq i j) (sg c.w A (sx c.k i j))
/-- a minor of `B` -/
def Cert.lam (p r a : Nat) : Quad :=
  subQ (mulQ c.d (c.Bq p (slot 4 c.ca a)) (c.Bq r (slot 4 c.cb a))) (mulQ c.d (c.Bq p (slot 4 c.cb a)) (c.Bq r (slot 4 c.ca a)))

/-- a table with `n` rows of `m` entries -/
def tab2 (n m : Nat) (f : Nat → Nat → (Quad → Bool) → Bool) (k : List (List Quad) → Bool) : Bool := mkC n (fun i => mkC m (f i)) k
def tab3 (n m l : Nat) (f : Nat → Nat → Nat → (Quad → Bool) → Bool) (k : List (List (List Quad)) → Bool) : Bool := mkC n (fun i => tab2 m l (f i)) k

/-- the table of `B H Bᵀ`; `Bt` = rows of `B`, `Ht` = rows of `H` -/
def bhb (d n k : Nat) (Bt Ht : List (List Quad)) (K : List (List Quad) → Bool) : Bool :=
  tab2 n k (fun p i F => dotC d F (nth [] Bt p) (nth [] Ht i) zQ) fun BH => tab2 n n (fun p q F => dotC d F (nth [] BH p) (nth [] Bt q) zQ) K

/-- the entry `(e, f)` of the matrix of the form, for the pairs `e = (p, q)`, `f = (r, s)`: `F1`, `F2` receive the two products of the compound -/
def Cert.ent (Ws : List (List (List Quad))) (La Va : List (List (List Quad))) (e f p q r s : Nat) (F : Quad → Bool) : Bool :=
  dotC c.d (fun v1 => dotC c.d (fun v2 =>
    frcQ (subQ (subQ
      (mulQ c.d (Nat.mul c.S (Nat.mul (Nat.mul c.z c.z) c.τd), 0, 0, 0)
        (addQ (mulQ c.d (c.tq e) (nth zQ (nth [] (nth [] Ws (slot 8 c.ty e)) r) s)) (mulQ c.d (c.tq f) (nth zQ (nth [] (nth [] Ws (slot 8 c.ty f)) p) q))))
      (mulQ c.d (Nat.mul c.τn (Nat.mul (Nat.mul c.z c.z) (Nat.mul c.z c.z)), 0, 0, 0) (addQ (mulQ c.d (c.Mq p r) (c.Mq q s)) (mulQ c.d (c.Mq p s) (c.Mq q r)))))
      (mulQ c.d (Nat.mul c.S c.τd, 0, 0, 0)
        (addQ (mulQ c.d (Nat.mul (Nat.mul c.z c.z) (Nat.mul c.z c.z), 0, 0, 0) (mulQ c.d (mulQ c.d (c.tq e) (c.tq f)) (c.Cq e f))) (addQ v1 v2)))) F)
    (nth [] (nth [] La p) s) (nth [] (nth [] Va q) r) zQ) (nth [] (nth [] La p) r) (nth [] (nth [] Va q) s) zQ

/-- the final matrix is positive definite -/
def Cert.final (Ws : List (List (List Quad))) : Bool :=
  tab3 c.n c.n c.m (fun p r a F => frcQ (c.lam p r a) F) fun La =>
  tab2 c.m c.m (fun a b F => frcQ (c.Dq a b) F) fun Dt =>
  tab3 c.n c.n c.m (fun q s a F => dotC c.d F (nth [] Dt a) (nth [] (nth [] La q) s) zQ) fun Va =>
  tab2 c.h c.h (fun e f F => Bool.rec (F zQ) (c.ent Ws La Va e f (slot 4 c.fs e) (slot 4 c.sn e) (slot 4 c.fs f) (slot 4 c.sn f) F) (Nat.ble e f)) fun T =>
  pd c.d c.h c.wF fun e f => nth zQ (nth [] T e) f

/-- the tables `B (L - A) Bᵀ` for the matrices `A` of the list (in reverse order in front of `Ws`), all `A` positive definite -/
def Cert.types (Bt : List (List Quad)) (K : List (List (List Quad)) → Bool) : List (Nat × Wit) → List (List (List Quad)) → Bool :=
  List.rec (motive := fun _ => List (List (List Quad)) → Bool) K
    (fun a _ ih Ws => pd c.d c.k a.2 (fun i j => sg c.w a.1 (sx c.k i j)) &&
      tab2 c.k c.k (fun i j F => frcQ (c.Hq a.1 i j) F) fun Ht => bhb c.d c.n c.k Bt Ht fun W => ih (W :: Ws))

/-- equal numbers -/
def eqQ (x y : Quad) : Bool := Nat.beq (Nat.add x.1 y.2.1) (Nat.add y.1 x.2.1) && Nat.beq (Nat.add x.2.2.1 y.2.2.2) (Nat.add y.2.2.1 x.2.2.2)

/-- for all `i < n` -/
def allN (n : Nat) (f : Nat → Bool) : Bool := Nat.rec true (fun i ih => f i && ih) n

/-- the tests about the reference: `G = X diag(E / g) Xᵀ`, `Bᵀ X = 0`, `E > 0`, `E J = γ g`, `Xᵀ M X - 1 / E > 0` -/
def Cert.refOk : Bool :=
  tab2 c.n 4 (fun p j F => frcQ (c.Xq p j) F) fun Xt => tab2 4 c.n (fun j p F => frcQ (c.Xq p j) F) fun Xc => tab2 c.k c.n (fun i p F => frcQ (c.Bq p i) F) fun Bc =>
  tab2 c.n 4 (fun p j F => frcQ (mulQ c.d (c.Xq p j) (sq c.w c.E j)) F) fun XE =>
  allN c.n (fun p => allN c.n fun q => dotC c.d (fun v => eqQ v (mulQ c.d (c.u, 0, 0, 0) (sq c.w c.G (Nat.add (Nat.mul c.n p) q)))) (nth [] XE p) (nth [] Xt q) zQ) &&
  (allN c.k (fun i => allN 4 fun j => dotC c.d (fun v => eqQ v zQ) (nth [] Bc i) (nth [] Xc j) zQ) &&
  (allN 4 (fun j => posQ c.d (red (sq c.w c.E j)) && eqQ (mulQ c.d (sq c.w c.E j) (sq c.w c.J j)) (Nat.mul c.γ (Nat.mul c.u c.v), 0, 0, 0)) &&
  tab2 c.n c.n (fun p q F => frcQ (c.Mq p q) F) fun Mt => tab2 4 c.n (fun j p F => dotC c.d F (nth [] Mt p) (nth [] Xc j) zQ) fun MX =>
  tab2 4 4 (fun i j F => dotC c.d F (nth [] Xc i) (nth [] MX j) zQ) fun Q =>
  pd c.d 4 c.wX fun i j => subQ (mulQ c.d (c.γ, 0, 0, 0) (nth zQ (nth [] Q i) j)) (Bool.rec zQ (mulQ c.d (c.S, 0, 0, 0) (sq c.w c.J i)) (Nat.beq i j))))

noncomputable def lenT : List (Nat × Wit) → Nat := List.rec 0 fun _ _ ih => Nat.succ ih

/-- **the checker** -/
def Cert.check : Bool :=
  Nat.blt 0 c.S && (Nat.blt 0 c.z && (Nat.blt 0 c.τd && (Nat.blt 0 (Nat.mul c.u c.v) && (Nat.blt 0 c.γ &&
  pd c.d c.m c.wD c.Dq &&
  tab2 c.n c.k (fun p i F => frcQ (c.Bq p i) F) fun Bt => c.refOk &&
  tab2 c.k c.k (fun i j F => frcQ (c.Lq i j) F) fun Lt => bhb c.d c.n c.k Bt Lt fun Z =>
  pd c.d c.n c.wP (fun i j => addQ (mulQ c.d (Nat.mul c.z c.z, 0, 0, 0) (c.Mq i j)) (nth zQ (nth [] Z i) j)) &&
  (pd c.d c.n c.wM (fun i j => subQ (mulQ c.d (Nat.mul c.z c.z, 0, 0, 0) (c.Mq i j)) (nth zQ (nth [] Z i) j)) &&
  allN c.h (fun e => Nat.ble (slot 8 c.ty e) (lenT c.As)) && allN c.m (fun a => Nat.blt (slot 4 c.ca a) c.k && Nat.blt (slot 4 c.cb a) c.k) && c.types Bt c.final c.As [Z])))))

end
end LinesR4.LocalK
