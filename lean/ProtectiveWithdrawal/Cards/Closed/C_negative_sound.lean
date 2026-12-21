module

public import ProtectiveWithdrawal.Cards.Solutions.S_negative_sound_v1
public import ProtectiveWithdrawal.Cards.Closed.C_level_order
public import ProtectiveWithdrawal.Cards.Closed.C_replies
public import ProtectiveWithdrawal.Cards.Closed.C_rank_depth
public import ProtectiveWithdrawal.Cards.Closed.C_ranks_first
public import ProtectiveWithdrawal.Cards.Closed.C_ranks_last

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_negative_sound : T_negative_sound := S_negative_sound_v1 C_level_order C_replies C_rank_depth C_ranks_first C_ranks_last

end ProtectiveWithdrawal.Cards
