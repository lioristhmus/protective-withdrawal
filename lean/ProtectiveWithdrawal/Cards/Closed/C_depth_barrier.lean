module

public import ProtectiveWithdrawal.Cards.Solutions.S_depth_barrier_v1
public import ProtectiveWithdrawal.Cards.Closed.C_rank_depth
public import ProtectiveWithdrawal.Cards.Closed.C_replies
public import ProtectiveWithdrawal.Cards.Closed.C_ranks_first
public import ProtectiveWithdrawal.Cards.Closed.C_ranks_last

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_depth_barrier : T_depth_barrier := S_depth_barrier_v1 C_rank_depth C_replies C_ranks_first C_ranks_last

end ProtectiveWithdrawal.Cards
