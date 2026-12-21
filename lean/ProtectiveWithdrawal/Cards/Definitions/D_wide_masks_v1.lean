module

public import ProtectiveWithdrawal.Cards.Definitions.D_frontier_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_box_count_v1
public meta import ProtectiveWithdrawal.Cards.Definitions.D_frontier_v1
public meta import ProtectiveWithdrawal.Cards.Definitions.D_box_count_v1
import Lean

@[expose] public section

namespace ProtectiveWithdrawal.Cards

set_option compiler.extract_closed false
set_option Elab.async false

-- Elaboration produces tables of numerals. Verification uses these literals.
private def emitMasks (bs : List (List Nat)) : Lean.Elab.Tactic.TacticM Unit := do
  let xs := bs.flatten
  let rows := (List.range 15).map fun i =>
    let h := PWBoxBits (xs.zipWith (fun x y =>
      (x >>> (5*(i+1))) == (y >>> (5*(i+1)))) xs.tail)
    (List.range 5).map fun k =>
      let a := PWBoxBits (xs.map fun x => ((x >>> (5*i)) &&& 31) == k)
      (a, PWBoxSpread 14 1 h a)
  (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr rows)

local elab "generate_masks " t:tactic : tactic =>
  Lean.withoutExporting (Lean.Elab.Tactic.evalTactic t)

set_option maxHeartbeats 30000000 in
/-- Stage 10 candidate pairs of exact and expanded masks for success corners.
Rows are indexed by reader and columns by load. -/
noncomputable def PWWidePosMasks (i : ℕ) : List (ℕ × ℕ) :=
  let rows : List (List (ℕ × ℕ)) := by generate_masks run_tac emitMasks PWPos10
  rows.getD i []

set_option maxHeartbeats 30000000 in
/-- Stage 10 candidate pairs for the reflected failure corners, in the same order. -/
noncomputable def PWWideNegMasks (i : ℕ) : List (ℕ × ℕ) :=
  let rows : List (List (ℕ × ℕ)) := by generate_masks run_tac emitMasks PWNeg10
  rows.getD i []

end ProtectiveWithdrawal.Cards
