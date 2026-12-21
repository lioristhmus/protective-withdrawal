module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- With both departmental rules and five rounds between requests, a
causal policy keeps every load at most 24.5 for each recovery R ≥ 10.5. -/
def T_upper_lift : Prop :=
  ∀ R : ℝ, 21 / 2 ≤ R → PWRecFeasible R (49 / 2)

end ProtectiveWithdrawal.Cards
