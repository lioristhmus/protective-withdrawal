module

public import Mathlib.Data.Nat.Notation

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Summary of a box diagram node. The fields are membership and generator
masks on the list of suffixes, the number of points and a validity flag. -/
abbrev PWBoxNode := ℕ × ℕ × ℕ × Bool

/-- The empty diagram. Missing rows and child zero denote this node. -/
def PWBoxZero : PWBoxNode := (0, 0, 0, true)

/-- A layer is stored in blocks. Row 1 starts at (0,0), row 33 at (1,0). -/
def PWBoxGet (t : List (List PWBoxNode)) (j : ℕ) : PWBoxNode :=
  if j == 0 then PWBoxZero
  else (t.getD ((j-1) / 32) []).getD ((j-1) % 32) PWBoxZero

/-- List index zero occupies the low bit. -/
def PWBoxBits (bs : List Bool) : ℕ :=
  bs.foldr (fun b a => 2*a + b.toNat) 0

/-- A link from j to j+s allows a mark to travel in either direction.
Each round doubles the link distance. -/
def PWBoxSpread : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, a => a
  | n+1, s, h, a =>
    PWBoxSpread n (s+s) (h &&& (h >>> s))
      (a ||| (h &&& (a >>> s)) ||| ((h &&& a) <<< s))

/-- Exact digit mask and its expansion along equal higher digits. -/
def PWBoxMasks (boxes : List ℕ) (i k : ℕ) : ℕ × ℕ :=
  let a := PWBoxBits (boxes.map fun b => ((b >>> (5*i)) &&& 31) == k)
  let h := PWBoxBits (boxes.zipWith (fun x y =>
    (x >>> (5*(i+1))) == (y >>> (5*(i+1)))) boxes.tail)
  (a, PWBoxSpread 10 1 h a)

/-- Adjoin one branch. Check nesting and require every newly exposed
generator to have a representative at the indicated digit. -/
def PWBoxJoin (m : ℕ × ℕ) (child : PWBoxNode) (above : ℕ) (t : PWBoxNode) :
    PWBoxNode :=
  let b := child.2.1 &&& (child.2.1 ^^^ above)
  (t.1 ||| (m.1 &&& child.1), t.2.1 ||| (m.1 &&& b), t.2.2.1 + child.2.2.1,
   t.2.2.2 && child.2.2.2 && ((child.1 &&& above) == above) && ((m.2 &&& b) == b))

/-- Process n digits starting at k, with the largest digit visited first. -/
def PWBoxBranches (m : ℕ → ℕ × ℕ) (c : ℕ → PWBoxNode) : ℕ → ℕ → PWBoxNode
  | 0, _ => PWBoxZero
  | n+1, k => PWBoxJoin (m k) (c k) (if n == 0 then 0 else (c (k+1)).1)
      (PWBoxBranches m c n (k+1))

/-- Count a layer. In each row bits 9k through 9k+8 give the child for digit k. -/
def PWBoxLayer (boxes : List ℕ) (i : ℕ) (rows : List (List ℕ))
    (t : List (List PWBoxNode)) : List (List PWBoxNode) :=
  rows.map fun block => block.map fun r =>
    PWBoxBranches (PWBoxMasks boxes i)
      (fun k => PWBoxGet t ((r >>> (9*k)) &&& 511)) 5 0

/-- The graph is given root first. At the terminal layer child 1 denotes
the unique empty tuple when there is a corner to represent it. -/
def PWBoxRun (boxes : List ℕ) (i : ℕ) :
    List (List (List ℕ)) → List (List PWBoxNode)
  | [] =>
    let u := 2^boxes.length - 1
    [[(u, u, 1, !boxes.isEmpty)]]
  | rows :: rest => PWBoxLayer boxes i rows (PWBoxRun boxes (i+1) rest)

/-- Check the root, including coverage of all input corners. -/
def PWBoxCheck (boxes : List ℕ) (graph : List (List (List ℕ))) (count : ℕ) : Bool :=
  let t := PWBoxGet (PWBoxRun boxes 0 graph) 1
  t.2.2.2 && (t.1 == 2^boxes.length - 1) && (t.2.2.1 == count)

end ProtectiveWithdrawal.Cards
