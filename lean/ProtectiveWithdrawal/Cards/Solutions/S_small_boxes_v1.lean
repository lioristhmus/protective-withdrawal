module

public import ProtectiveWithdrawal.Cards.Theorems.T_small_boxes
public import ProtectiveWithdrawal.Cards.Theorems.T_box_count
meta import ProtectiveWithdrawal.Cards.Definitions.D_frontier_v1
meta import ProtectiveWithdrawal.Cards.Definitions.D_box_count_v1
import Lean

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/- The generator from the quiet count runs on each list independently.
Each list is already in ascending packed order. At a node, filter by the
current digit and discard dominated suffixes before sharing equal children.
The generated rows and tables are numerical data for the kernel checks. -/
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

private def makeGraph (boxes : List Nat) (depth : Nat) : Option (List (List (List Nat))) := Id.run do
  let mut current := #[boxes.reverse]
  let mut out := []
  let mut nodes := 1
  for _ in List.range depth do
    let mut used := 0
    let mut nextIds : Std.HashMap (List Nat) Nat := {}
    let mut layer := #[]
    let mut rows := #[]
    for m in current do
      let mut row := 0
      for k in List.range 5 do
        let some (q, c) := prune m k (3000000-used) | return none
        used := used+c
        if !q.isEmpty then
          if !nextIds.contains q then
            if nodes + layer.size ≥ 50000 || layer.size ≥ 511 then return none
            layer := layer.push q
            nextIds := nextIds.insert q layer.size
          row := row + (nextIds.getD q 0 <<< (9*k))
      rows := rows.push row
    nodes := nodes + layer.size
    current := layer
    out := (List.range ((rows.size+31)/32)).map (fun j =>
      (rows.extract (32*j) (32*j+32)).toList) :: out
  return some out.reverse

private abbrev Diagram := List (List (List Nat))
private abbrev Table := List (List PWBoxNode)
private abbrev Cert := Diagram × List Table

/- Save an intermediate result every three layers. Separate kernel checks
can then release their reductions before the next triple is checked. -/
private def certificate (xs : List Nat) : Option Cert := do
  let g ← makeGraph xs 15
  let mut t := PWBoxRun xs 15 []
  let mut ts := [t]
  for (rows,i) in g.zipIdx.reverse do
    t := PWBoxLayer xs i rows t
    if i % 3 == 0 then ts := t :: ts
  return (g, ts)

set_option maxRecDepth 4096 in
private noncomputable def posData : Cert := by
  run_tac
    let some c := certificate PWPos11.flatten | throwError "positive diagram failed"
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr c)

set_option maxRecDepth 4096 in
private noncomputable def negData : Cert := by
  run_tac
    let some c := certificate PWNeg11.flatten | throwError "negative diagram failed"
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr c)

private def table (c : Cert) (i : Nat) : Table := c.2.getD (i/3) []
private def correct (xs : List Nat) (c : Cert) (i : Nat) : Prop :=
  PWBoxRun xs i (c.1.drop i) = table c i

private theorem step {xs : List Nat} {c : Cert} (i : Nat) (h : i+2 < c.1.length)
    (next : correct xs c (i+3))
    (check : PWBoxLayer xs i c.1[i]
      (PWBoxLayer xs (i+1) c.1[i+1]
        (PWBoxLayer xs (i+2) c.1[i+2] (table c (i+3)))) = table c i) :
    correct xs c i := by
  unfold correct at *
  rw [List.drop_eq_getElem_cons (show i < c.1.length by omega), PWBoxRun,
    List.drop_eq_getElem_cons (show i+1 < c.1.length by omega), PWBoxRun,
    List.drop_eq_getElem_cons h, PWBoxRun, next, check]

private theorem pos15 : correct PWPos11.flatten posData 15 := by
  unfold correct
  decide +kernel

private theorem pos12 : correct PWPos11.flatten posData 12 :=
  step 12 (by decide +kernel) pos15 (by decide +kernel)

private theorem pos9 : correct PWPos11.flatten posData 9 :=
  step 9 (by decide +kernel) pos12 (by decide +kernel)

private theorem pos6 : correct PWPos11.flatten posData 6 :=
  step 6 (by decide +kernel) pos9 (by decide +kernel)

private theorem pos3 : correct PWPos11.flatten posData 3 :=
  step 3 (by decide +kernel) pos6 (by decide +kernel)

private theorem pos0 : correct PWPos11.flatten posData 0 :=
  step 0 (by decide +kernel) pos3 (by decide +kernel)

private theorem neg15 : correct PWNeg11.flatten negData 15 := by
  unfold correct
  decide +kernel

private theorem neg12 : correct PWNeg11.flatten negData 12 :=
  step 12 (by decide +kernel) neg15 (by decide +kernel)

private theorem neg9 : correct PWNeg11.flatten negData 9 :=
  step 9 (by decide +kernel) neg12 (by decide +kernel)

private theorem neg6 : correct PWNeg11.flatten negData 6 :=
  step 6 (by decide +kernel) neg9 (by decide +kernel)

private theorem neg3 : correct PWNeg11.flatten negData 3 :=
  step 3 (by decide +kernel) neg6 (by decide +kernel)

private theorem neg0 : correct PWNeg11.flatten negData 0 :=
  step 0 (by decide +kernel) neg3 (by decide +kernel)

/-- Apply box-counting soundness to both independent depth-fifteen diagrams. -/
theorem S_small_boxes_v1 (count : T_box_count) : T_small_boxes := by
  constructor
  · apply count PWPos11.flatten 15 posData.1 128948 (by decide +kernel)
    have root : PWBoxRun PWPos11.flatten 0 posData.1 = table posData 0 := by
      simpa only [correct, List.drop_zero] using pos0
    unfold PWBoxCheck
    rw [root]
    decide +kernel
  · apply count PWNeg11.flatten 15 negData.1 30517449177 (by decide +kernel)
    have root : PWBoxRun PWNeg11.flatten 0 negData.1 = table negData 0 := by
      simpa only [correct, List.drop_zero] using neg0
    unfold PWBoxCheck
    rw [root]
    decide +kernel

end ProtectiveWithdrawal.Cards
