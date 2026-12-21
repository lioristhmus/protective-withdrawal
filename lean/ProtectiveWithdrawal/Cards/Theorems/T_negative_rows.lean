module

public import ProtectiveWithdrawal.Cards.Definitions.D_negative_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_negative_book_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3. Every auxiliary exclusion row passes the local check
with the recorded replies, including all links needed at that row. -/
def T_negative_rows : Prop :=
  ∀ i, i < 2107 → PWNegRow PWNegBook PWReplies i = true

end ProtectiveWithdrawal.Cards
