module

public import ProtectiveWithdrawal.Cards.Definitions.D_row_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_book_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- At zero, every successful stored reply after holder four leads to
a rank below thirteen. Slots of rank at most one have action zero. -/
def T_rank_depth : Prop :=
  (PWReplies.all fun w => match PWPlay 0 (PWBump 4 :: w) with
    | none => true
    | some y => PWEarlier PWBook 13 y) = true ∧
  ∀ i, i < 16381 → (PWBook.1 i >>> 78) ≤ 1 → ((PWBook.1 i >>> 75) &&& 7) = 0

end ProtectiveWithdrawal.Cards
