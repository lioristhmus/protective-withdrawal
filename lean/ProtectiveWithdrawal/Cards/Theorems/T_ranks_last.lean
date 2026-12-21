module

public import ProtectiveWithdrawal.Cards.Definitions.D_row_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_book_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Slots 8192 through 16383 of the A.3 table pass the local test
with the candidate replies, including the three extra indices. -/
def T_ranks_last : Prop :=
  ∀ i, 8192 ≤ i → i < 16384 → PWRow PWBook PWReplies i = true

end ProtectiveWithdrawal.Cards
