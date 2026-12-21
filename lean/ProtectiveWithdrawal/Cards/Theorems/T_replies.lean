module

public import ProtectiveWithdrawal.Cards.Definitions.D_book_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_arena_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3. After forcing holder four from zero, the stored replies
are exactly the enumerated four-step continuations in order, including
the check for five more quiet days. Their list has length 252. -/
def T_replies : Prop :=
  PWReplies = PWTails ∧ PWReplies.length = 252

end ProtectiveWithdrawal.Cards
