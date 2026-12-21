module

public import ProtectiveWithdrawal.Cards.Solutions.S_reg_cost_v1
public import ProtectiveWithdrawal.Cards.Closed.C_minimal_pool
public import ProtectiveWithdrawal.Cards.Closed.C_outside_count
public import ProtectiveWithdrawal.Cards.Closed.C_departments

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_reg_cost : T_reg_cost := S_reg_cost_v1 C_minimal_pool C_outside_count C_departments

end ProtectiveWithdrawal.Cards
