module

public import ProtectiveWithdrawal.Cards.Solutions.S_exchange_v1
public import ProtectiveWithdrawal.Cards.Closed.C_eligibility
public import ProtectiveWithdrawal.Cards.Closed.C_odd_pool
public import ProtectiveWithdrawal.Cards.Closed.C_window_class

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_exchange : T_exchange := S_exchange_v1 C_eligibility C_odd_pool C_window_class

end ProtectiveWithdrawal.Cards
