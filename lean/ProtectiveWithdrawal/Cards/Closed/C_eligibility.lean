module

public import ProtectiveWithdrawal.Cards.Solutions.S_eligibility_v1
public import ProtectiveWithdrawal.Cards.Closed.C_policy_count
public import ProtectiveWithdrawal.Cards.Closed.C_greedy_count
public import ProtectiveWithdrawal.Cards.Closed.C_spread_load
public import ProtectiveWithdrawal.Cards.Closed.C_quiet_tail
public import ProtectiveWithdrawal.Cards.Closed.C_quiet_window
public import ProtectiveWithdrawal.Cards.Closed.C_window_lift

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_eligibility : T_eligibility := S_eligibility_v1 C_policy_count C_greedy_count C_spread_load C_quiet_tail C_quiet_window C_window_lift

end ProtectiveWithdrawal.Cards
