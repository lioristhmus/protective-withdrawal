module

public import ProtectiveWithdrawal.Cards.Definitions.D_wide_source_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_frontier_v1
public meta import ProtectiveWithdrawal.Cards.Definitions.D_wide_source_v1
public meta import ProtectiveWithdrawal.Cards.Definitions.D_frontier_v1
import Lean

@[expose] public section

namespace ProtectiveWithdrawal.Cards

set_option compiler.extract_closed false
set_option Elab.async false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
/-- Stage ten, layer 10. Candidate edge, positive and reflected negative
tables in blocks of 32, including row zero. -/
noncomputable def PWData10_10 : List (List ℕ) × List (List ℕ) × List (List ℕ) := by
  run_tac
    let some [d] := PWGenerateWide PWPos10 PWNeg10 15 10 11
      | throwError "failed to generate candidate tables"
    Lean.logInfo m!"Candidate layer widths {([d]).map (fun t => t.1.flatten.length)}"
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr d)

end ProtectiveWithdrawal.Cards
