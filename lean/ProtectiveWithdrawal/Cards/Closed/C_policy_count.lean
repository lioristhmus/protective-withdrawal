module

public import ProtectiveWithdrawal.Cards.Solutions.S_policy_count_v1
public import ProtectiveWithdrawal.Cards.Closed.C_cycle_count

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_policy_count : T_policy_count := S_policy_count_v1 C_cycle_count

end ProtectiveWithdrawal.Cards
