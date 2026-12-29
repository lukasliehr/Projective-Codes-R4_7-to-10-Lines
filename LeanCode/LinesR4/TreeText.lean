import CAPNumeral.Hex
import LinesR4.TreeChecker

/-!
# Reading a box tree from a string

The term `tree% "n02 n1b z1f… z… z…"` is a box tree in preorder: `n` with two hexadecimal digits bisects the box at this edge, and `z` with hexadecimal digits is a leaf with its data. The elaborator only
writes the term; the kernel checks the statements about it.
-/

open Lean Elab Term
namespace LinesR4.Tree

partial def readTree (b : ByteArray) (i : Nat) : Except String (Expr × Nat) := do
  if i ≥ b.size then throw "tree%: the text ends too early"
  let c := b.get! i
  if c == 32 || c == 10 then readTree b (i + 1)
  else if c == 110 then
    let some e := CAP.Transport.hexValue b (i + 1) (i + 3) | throw "tree%: edge"
    let (l, j) ← readTree b (i + 3)
    let (r, k) ← readTree b j
    return (mkApp3 (mkConst ``T.node) (mkRawNatLit e) l r, k)
  else if c == 122 then
    let mut j := i + 1
    while j < b.size && b.get! j != 32 && b.get! j != 10 do j := j + 1
    let some z := CAP.Transport.hexValue b (i + 1) j | throw "tree%: leaf"
    return (mkApp (mkConst ``T.leaf) (mkRawNatLit z), j)
  else throw "tree%: unknown character"

syntax (name := treeStx) "tree% " str : term

@[term_elab treeStx] def elabTree : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  match readTree s.toUTF8 0 with
  | .ok (e, _) => return e
  | .error m => throwError m

end LinesR4.Tree
