module

public import ProtectiveWithdrawal.Cards.Definitions.D_stages_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_frontier_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Each listed success bound has an orbit representative passing the
corresponding stage test in Appendix A.3. -/
def T_positive_levels : Prop :=
  (∀ b ∈ PWPos11.flatten, PWLevel 11 (PWOrbit b)) ∧
    (∀ b ∈ PWPos10.flatten, PWLevel 10 (PWOrbit b))

end ProtectiveWithdrawal.Cards
