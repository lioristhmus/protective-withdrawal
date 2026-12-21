module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- A feasible causal policy below capacity 24.5 at recovery 10.5 would
give a set of states containing zero and satisfying the scaled game
conditions at every date when a request is possible. -/
def T_lower_bridge : Prop :=
  ∀ B : ℝ, B < 49 / 2 → PWRecFeasible (21 / 2) B → ∃ W, PWRecGame W

end ProtectiveWithdrawal.Cards
