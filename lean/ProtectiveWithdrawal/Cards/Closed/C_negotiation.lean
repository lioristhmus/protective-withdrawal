module

public import ProtectiveWithdrawal.Cards.Solutions.S_negotiation_v1
public import ProtectiveWithdrawal.Cards.Closed.C_reg_cost
public import ProtectiveWithdrawal.Cards.Closed.C_fifteen
public import ProtectiveWithdrawal.Cards.Closed.C_lottery
public import ProtectiveWithdrawal.Cards.Closed.C_mixed_zero

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_negotiation : T_negotiation := S_negotiation_v1 C_reg_cost C_fifteen C_lottery C_mixed_zero

end ProtectiveWithdrawal.Cards
