module

public import ProtectiveWithdrawal.Cards.Solutions.S_volunteer_v1
public import ProtectiveWithdrawal.Cards.Closed.C_reg_cost
public import ProtectiveWithdrawal.Cards.Closed.C_departments

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_volunteer : T_volunteer := S_volunteer_v1 C_reg_cost C_departments

end ProtectiveWithdrawal.Cards
