module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1
public import Mathlib.Order.Bounds.Defs

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- With both departmental rules and five rounds between requests, a
finite capacity exists for real recovery R ≥ 8 exactly when R ≥ 10.5.
In that range a least capacity exists and is at most 24.5. At recovery
10.5 the least capacity is exactly 24.5. -/
def T_recovery : Prop :=
  (∀ R : ℝ, 8 ≤ R →
    ((∃ B, PWRecFeasible R B) ↔ 21 / 2 ≤ R) ∧
    (21 / 2 ≤ R → ∃ B, IsLeast {C | PWRecFeasible R C} B ∧ B ≤ 49 / 2)) ∧
  IsLeast {C | PWRecFeasible (21 / 2) C} (49 / 2)

end ProtectiveWithdrawal.Cards
