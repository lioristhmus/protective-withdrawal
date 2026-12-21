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
/-- Stage ten, layers 11 through 14. Candidate edge, positive and reflected negative
tables in blocks of 32, including row zero. -/
noncomputable def PWData10_E : List (List (List ℕ) × List (List ℕ) × List (List ℕ)) := by
  run_tac
    let some d := PWGenerateWide PWPos10 PWNeg10 15 11 15
      | throwError "failed to generate candidate tables"
    unless d.length == 4 do throwError "unexpected number of layers"
    Lean.logInfo m!"Candidate layer widths {(d).map (fun t => t.1.flatten.length)}"
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr d)

/-- Shared edges, positive and reflected negative rows at coordinate 11. -/
noncomputable def PWData10_11 : List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  PWData10_E.getD 0 ([], [], [])

/-- Shared edges, positive and reflected negative rows at coordinate 12. -/
noncomputable def PWData10_12 : List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  PWData10_E.getD 1 ([], [], [])

/-- Shared edges, positive and reflected negative rows at coordinate 13. -/
noncomputable def PWData10_13 : List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  PWData10_E.getD 2 ([], [], [])

/-- Shared edges, positive and reflected negative rows at coordinate 14. -/
noncomputable def PWData10_14 : List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  PWData10_E.getD 3 ([], [], [])

end ProtectiveWithdrawal.Cards
