module

public import ProtectiveWithdrawal.Cards.Solutions.S_tree_policy_v1
public import ProtectiveWithdrawal.Cards.Closed.C_charge_tree
public import ProtectiveWithdrawal.Cards.Closed.C_offer_tools
public import ProtectiveWithdrawal.Cards.Closed.C_width
public import ProtectiveWithdrawal.Cards.Closed.C_discount_policy

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_tree_policy : T_tree_policy := S_tree_policy_v1 C_charge_tree C_offer_tools C_width C_discount_policy

end ProtectiveWithdrawal.Cards
