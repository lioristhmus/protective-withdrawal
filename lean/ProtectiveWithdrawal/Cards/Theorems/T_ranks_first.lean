module

public import ProtectiveWithdrawal.Cards.Definitions.D_row_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_book_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- The A.3 table contains zero at rank below nineteen and passes the
local test with the candidate replies for each slot below 8192. -/
def T_ranks_first : Prop :=
  PWEarlier PWBook 19 0 = true ∧
    ∀ i, i < 8192 → PWRow PWBook PWReplies i = true

end ProtectiveWithdrawal.Cards
