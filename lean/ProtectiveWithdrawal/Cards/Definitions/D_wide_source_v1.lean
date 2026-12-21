module

public import ProtectiveWithdrawal.Cards.Definitions.D_box_count_v1
import Std.Data.HashMap.Basic

namespace ProtectiveWithdrawal.Cards

/- Candidate construction only. A check of the resulting literals can
recompute each row from its children without depending on the search. -/

private def guardBits := (List.range 15).foldl (fun a i => a + (16 <<< (5*i))) 0
private def dominates (x y : Nat) : Bool := ((x+guardBits-y) &&& guardBits) == guardBits

private def prune (xs : List Nat) (k budget : Nat) : Option (List Nat × Nat) := Id.run do
  let mut ys : List Nat := []
  let mut used := 0
  for x in xs do
    if (x &&& 31) ≥ k then
      let y := x >>> 5
      let mut keep := true
      for z in ys do
        if used == budget then return none
        used := used+1
        if dominates z y then
          keep := false
          break
      if keep then ys := y :: ys
  return some (ys.reverse, used)

private def makeGraph (boxes : List Nat) (depth : Nat) : Option (List (Nat × Array Nat)) := Id.run do
  let mut current := #[[],boxes.reverse]
  let mut out := []
  let mut nodes := 1
  let mut used := 0
  for i in List.range depth do
    let mut nextIds : Std.HashMap (List Nat) Nat := {}
    let mut layer := #[([] : List Nat)]
    let mut rows := #[]
    for m in current do
      let mut row := 0
      for k in List.range 5 do
        let some (q, c) := prune m k (20000000-used) | return none
        used := used+c
        if !q.isEmpty then
          if !nextIds.contains q then
            if nodes + layer.size ≥ 50000 || layer.size ≥ 12000 then return none
            layer := layer.push q
            nextIds := nextIds.insert q (layer.size-1)
          row := row + (nextIds.getD q 0 <<< (16*k))
      rows := rows.push row
    nodes := nodes + layer.size
    current := layer
    out := (i, rows) :: out
  return some out

private abbrev Blocks := List (List Nat)

private def blocks (rows : Array Nat) : Blocks :=
  (List.range ((rows.size+31)/32)).map fun j =>
    (rows.extract (32*j) (32*j+32)).toList

private def pack (w : Nat) (n : PWBoxNode) : Nat :=
  (((n.2.1 <<< w) + n.1) <<< 36) + (n.2.2.1 <<< 1) + n.2.2.2.toNat

private def leaves (w : Nat) (neg : Bool) : Array PWBoxNode :=
  let u := 2^w - 1
  let full := (u, u, 1, w != 0)
  if neg then #[full, PWBoxZero] else #[PWBoxZero, full]

private def advance (xs : List Nat) (neg : Bool) (i : Nat) (rows : Array Nat)
    (child : Array PWBoxNode) : Array PWBoxNode :=
  let h := PWBoxBits (xs.zipWith (fun x y =>
    (x >>> (5*(i+1))) == (y >>> (5*(i+1)))) xs.tail)
  let ms := (List.range 5).map fun k =>
    let a := PWBoxBits (xs.map fun x => ((x >>> (5*i)) &&& 31) == k)
    (a, PWBoxSpread 14 1 h a)
  rows.map fun r => PWBoxBranches (fun k => ms.getD k (0,0))
    (fun k => child[(r >>> (16*(if neg then 4-k else k))) &&& 65535]?.getD PWBoxZero) 5 0

/-- Generate candidate layers in increasing coordinate order, keeping lo ≤ i < hi.
The three blocked tables are shared edges, positive summaries and reflected
negative summaries. The source of the graph is the positive frontier. -/
public def PWGenerateWide (pos neg : List (List ℕ)) (depth lo hi : ℕ) :
    Option (List (List (List ℕ) × List (List ℕ) × List (List ℕ))) := do
  let p := pos.flatten
  let n := neg.flatten
  let g ← makeGraph p depth
  let wp := p.length
  let wn := n.length
  let mut cp := leaves wp false
  let mut cn := leaves wn true
  let mut out := []
  for (i, rows) in g do
    if i < lo then break
    cp := advance p false i rows cp
    cn := advance n true i rows cn
    if i < hi then
      out := (blocks rows, blocks (cp.map (pack wp)), blocks (cn.map (pack wn))) :: out
  return out

end ProtectiveWithdrawal.Cards
