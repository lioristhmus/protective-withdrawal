module

public import ProtectiveWithdrawal.Cards.Solutions.S_minimal_pool_v1
public import ProtectiveWithdrawal.Cards.Closed.C_eligibility
public import ProtectiveWithdrawal.Cards.Closed.C_outside_count
public import ProtectiveWithdrawal.Cards.Closed.C_window_class
public import ProtectiveWithdrawal.Cards.Closed.C_pair_cost

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_minimal_pool : T_minimal_pool := S_minimal_pool_v1 C_eligibility C_outside_count C_window_class C_pair_cost

end ProtectiveWithdrawal.Cards
