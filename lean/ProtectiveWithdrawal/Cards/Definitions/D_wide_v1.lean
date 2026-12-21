module

public import ProtectiveWithdrawal.Cards.Definitions.D_box_count_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- The exact digit column and its expansion along equal higher suffixes. -/
def PWWideMask (boxes : List ℕ) (i k : ℕ) : ℕ × ℕ :=
  let a := PWBoxBits (boxes.map fun b => ((b >>> (5*i)) &&& 31) == k)
  let h := PWBoxBits (boxes.zipWith (fun x y =>
    (x >>> (5*(i+1))) == (y >>> (5*(i+1)))) boxes.tail)
  (a, PWBoxSpread 14 1 h a)

/-- The five masks used at each of the fifteen layers. -/
def PWWideMasks (boxes : List ℕ) (m : ℕ → List (ℕ × ℕ)) : Prop :=
  ∀ i < 15, ∀ k < 5, (m i).getD k (0,0) = PWWideMask boxes i k

/-- Low to high, a word stores validity, a 35-bit count, w membership bits
and the generator mask. A missing word (zero) fails the validity check. -/
def PWWideUnpack (w x : ℕ) : PWBoxNode :=
  ((x >>> 36) &&& (2^w-1), x >>> (36+w), (x >>> 1) &&& (2^35-1), (x &&& 1) == 1)

/-- Index zero is a regular row. Each block holds up to 32 indexed rows. -/
def PWWideGet (w : ℕ) (t : List (List ℕ)) (j : ℕ) : PWBoxNode :=
  PWWideUnpack w ((t.getD (j / 32) []).getD (j % 32) 0)

/-- Select a 16-bit child index, reversing digit order for reflected boxes. -/
def PWWideChild (neg : Bool) (r k : ℕ) : ℕ :=
  (r >>> (16 * (if neg then 4-k else k))) &&& 65535

/-- Recompute every row of the block and compare the decoded summaries. -/
def PWWideBlock (neg : Bool) (w : ℕ) (ms : List (ℕ × ℕ))
    (edges child parent : List (List ℕ)) (j : ℕ) : Prop :=
  ((edges.getD j []).map fun r =>
    PWBoxBranches (fun k => ms.getD k (0,0))
      (fun k => PWWideGet w child (PWWideChild neg r k)) 5 0) =
    (parent.getD j []).map (PWWideUnpack w)

/-- Every stored parent block has been checked. -/
def PWWideStep (neg : Bool) (w : ℕ) (ms : List (ℕ × ℕ))
    (edges child parent : List (List ℕ)) : Prop :=
  ∀ j < parent.length, PWWideBlock neg w ms edges child parent j

/-- At depth fifteen, the two leaves represent the empty set and the
singleton empty tuple. The latter requires a corner for a valid summary. -/
def PWWideLeaves (neg : Bool) (w : ℕ) (t : List (List ℕ)) : Prop :=
  let u := 2^w-1
  let one : PWBoxNode := (u, u, 1, w != 0)
  t.map (List.map (PWWideUnpack w)) =
    if neg then [[one, PWBoxZero]] else [[PWBoxZero, one]]

/-- The root has index one, is valid, covers every corner and reports count. -/
def PWWideRoot (w : ℕ) (t : List (List ℕ)) (count : ℕ) : Bool :=
  let r := PWWideGet w t 1
  r.2.2.2 && (r.1 == 2^w-1) && (r.2.2.1 == count)

end ProtectiveWithdrawal.Cards
