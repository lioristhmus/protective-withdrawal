module

public import ProtectiveWithdrawal.Cards.Solutions.S_offer_examples_v1
public import ProtectiveWithdrawal.Cards.Closed.C_whole_policy
public import ProtectiveWithdrawal.Cards.Closed.C_two_offers
public import ProtectiveWithdrawal.Cards.Closed.C_offer_tools
public import ProtectiveWithdrawal.Cards.Closed.C_width
public import ProtectiveWithdrawal.Cards.Closed.C_bands

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_offer_examples : T_offer_examples := S_offer_examples_v1 C_whole_policy C_two_offers C_offer_tools C_width C_bands

end ProtectiveWithdrawal.Cards
