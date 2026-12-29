import LinesR4.TreeChecker

/-!
# Eight lines: the parameters of the box trees

`par8` contains the number of lines, the number of bits of the entries and of the ends of the boxes, and the scale `A`. `rowsOf8 k` is the list of the additional rows in the sign class `k`; only the
class 227 has such rows. A row is a pair `(h, b)` of numbers with `h = ∑ (h_e + 1) 2 ^ (64 e)` over the pairs `e` of lines in lexicographic order, and it stands for the inequality
`∑ h_e * (A |G_e|) ≤ b`. The rows are justified in `L8.Search`.
-/

namespace LinesR4

/-- the parameters of the box trees of 8 lines -/
noncomputable def Tree.par8 : Tree.Par := Tree.mkPar 8 12 1 40503782

/-- the additional rows of the class 227 of 8 lines -/
def rows8_227 : List (Nat × Nat) := [(0x1000000000000000200000000000000020000000000000002000000000000000200000000000000010000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000010000000000000002000000000000000200000000000000020000000000000002000000000000000100000000000000020000000000000002, 393053788)]

/-- the rows of the class number `k` of 8 lines -/
def rowsOf8 (k : Nat) : List (Nat × Nat) := bif Nat.beq k 227 then rows8_227 else []

end LinesR4
