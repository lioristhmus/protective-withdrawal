module

public import ProtectiveWithdrawal.Cards.Solutions.S_recovery_v1
public import ProtectiveWithdrawal.Cards.Closed.C_threshold
public import ProtectiveWithdrawal.Cards.Closed.C_upper_lift
public import ProtectiveWithdrawal.Cards.Closed.C_lower_bridge
public import ProtectiveWithdrawal.Cards.Closed.C_arena
public import ProtectiveWithdrawal.Cards.Closed.C_replies
public import ProtectiveWithdrawal.Cards.Closed.C_barrier
public import ProtectiveWithdrawal.Cards.Closed.C_ranks_first
public import ProtectiveWithdrawal.Cards.Closed.C_ranks_last

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_recovery : T_recovery := S_recovery_v1 C_threshold C_upper_lift C_lower_bridge C_arena C_replies C_barrier C_ranks_first C_ranks_last

end ProtectiveWithdrawal.Cards
