module

public import ProtectiveWithdrawal.Cards.Solutions.S_two_offers_v1
public import ProtectiveWithdrawal.Cards.Closed.C_discount_policy
public import ProtectiveWithdrawal.Cards.Closed.C_offer_tools

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_two_offers : T_two_offers := S_two_offers_v1 C_discount_policy C_offer_tools

end ProtectiveWithdrawal.Cards
