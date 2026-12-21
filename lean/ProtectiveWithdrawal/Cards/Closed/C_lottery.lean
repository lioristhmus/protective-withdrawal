module

public import ProtectiveWithdrawal.Cards.Solutions.S_lottery_v1
public import ProtectiveWithdrawal.Cards.Closed.C_reg_cost

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_lottery : T_lottery := S_lottery_v1 C_reg_cost

end ProtectiveWithdrawal.Cards
