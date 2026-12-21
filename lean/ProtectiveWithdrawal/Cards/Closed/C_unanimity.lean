module

public import ProtectiveWithdrawal.Cards.Solutions.S_unanimity_v1
public import ProtectiveWithdrawal.Cards.Closed.C_reg_cost

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_unanimity : T_unanimity := S_unanimity_v1 C_reg_cost

end ProtectiveWithdrawal.Cards
