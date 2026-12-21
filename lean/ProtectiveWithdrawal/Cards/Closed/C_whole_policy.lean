module

public import ProtectiveWithdrawal.Cards.Solutions.S_whole_policy_v1
public import ProtectiveWithdrawal.Cards.Closed.C_discount_policy
public import ProtectiveWithdrawal.Cards.Closed.C_offer_tools

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_whole_policy : T_whole_policy := S_whole_policy_v1 C_discount_policy C_offer_tools

end ProtectiveWithdrawal.Cards
