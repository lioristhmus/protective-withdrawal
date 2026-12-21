module

public import ProtectiveWithdrawal.Cards.Solutions.S_fifteen_v1
public import ProtectiveWithdrawal.Cards.Closed.C_eligibility
public import ProtectiveWithdrawal.Cards.Closed.C_departments
public import ProtectiveWithdrawal.Cards.Closed.C_affordable
public import ProtectiveWithdrawal.Cards.Closed.C_minimal_pool

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_fifteen : T_fifteen := S_fifteen_v1 C_eligibility C_departments C_affordable C_minimal_pool

end ProtectiveWithdrawal.Cards
