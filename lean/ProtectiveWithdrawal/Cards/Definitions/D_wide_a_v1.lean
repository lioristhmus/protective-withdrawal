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
/-- Stage ten, layers 0 through 7. Candidate edge, positive and reflected negative
tables in blocks of 32, including row zero. -/
noncomputable def PWData10_A : List (List (List ℕ) × List (List ℕ) × List (List ℕ)) := by
  run_tac
    let some d := PWGenerateWide PWPos10 PWNeg10 15 0 8
      | throwError "failed to generate candidate tables"
    unless d.length == 8 do throwError "unexpected number of layers"
    Lean.logInfo m!"Candidate layer widths {(d).map (fun t => t.1.flatten.length)}"
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr d)

/-- Shared edges, positive and reflected negative rows at coordinate 0. -/
noncomputable def PWData10_0 : List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  PWData10_A.getD 0 ([], [], [])

/-- Shared edges, positive and reflected negative rows at coordinate 1. -/
noncomputable def PWData10_1 : List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  PWData10_A.getD 1 ([], [], [])

/-- Shared edges, positive and reflected negative rows at coordinate 2. -/
noncomputable def PWData10_2 : List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  PWData10_A.getD 2 ([], [], [])

/-- Shared edges, positive and reflected negative rows at coordinate 3. -/
noncomputable def PWData10_3 : List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  PWData10_A.getD 3 ([], [], [])

/-- Shared edges, positive and reflected negative rows at coordinate 4. -/
noncomputable def PWData10_4 : List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  PWData10_A.getD 4 ([], [], [])

/-- Shared edges, positive and reflected negative rows at coordinate 5. -/
noncomputable def PWData10_5 : List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  PWData10_A.getD 5 ([], [], [])

/-- Shared edges, positive and reflected negative rows at coordinate 6. -/
noncomputable def PWData10_6 : List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  PWData10_A.getD 6 ([], [], [])

/-- Shared edges, positive and reflected negative rows at coordinate 7. -/
noncomputable def PWData10_7 : List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  PWData10_A.getD 7 ([], [], [])

end ProtectiveWithdrawal.Cards
