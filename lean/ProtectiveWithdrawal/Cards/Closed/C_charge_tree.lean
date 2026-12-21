module

public import ProtectiveWithdrawal.Cards.Solutions.S_charge_tree_v1
public import ProtectiveWithdrawal.Cards.Closed.C_power_mean
public import ProtectiveWithdrawal.Cards.Closed.C_power_potential

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_charge_tree : T_charge_tree := S_charge_tree_v1 C_power_mean C_power_potential

end ProtectiveWithdrawal.Cards
