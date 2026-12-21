module

public import ProtectiveWithdrawal.Cards.Definitions.D_negative_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3. For any auxiliary table passing every row check with
the recorded replies, a verified link excludes the queried orbit at
the given stage. No correctness of the table generator is assumed. -/
def T_negative_sound : Prop :=
  ∀ t : PWNegTable, (∀ i, i < 2107 → PWNegRow t PWReplies i = true) →
    ∀ j y cert, PWNegLink t j y cert = true → ¬ PWLevel j (PWOrbit y)

end ProtectiveWithdrawal.Cards
