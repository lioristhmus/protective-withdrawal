module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- With both departmental rules, five-round spacing and recovery at
least eight, any feasible real capacity requires recovery at least 10.5. -/
def T_threshold : Prop :=
  ∀ R B : ℝ, 8 ≤ R → PWRecFeasible R B → 21 / 2 ≤ R

end ProtectiveWithdrawal.Cards
