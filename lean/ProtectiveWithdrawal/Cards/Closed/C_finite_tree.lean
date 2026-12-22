module

public import ProtectiveWithdrawal.Cards.Solutions.S_finite_tree_v1
public import ProtectiveWithdrawal.Cards.Closed.C_charge_tree
public import ProtectiveWithdrawal.Cards.Closed.C_offer_tools
public import ProtectiveWithdrawal.Cards.Closed.C_width
public import ProtectiveWithdrawal.Cards.Closed.C_disc_mass

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_finite_tree : T_finite_tree := S_finite_tree_v1 C_charge_tree C_offer_tools C_width C_disc_mass

end ProtectiveWithdrawal.Cards
