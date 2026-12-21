module

public import ProtectiveWithdrawal.Cards.Solutions.S_five_backlog_v1
public import ProtectiveWithdrawal.Cards.Closed.C_shift_freq
public import ProtectiveWithdrawal.Cards.Closed.C_low_dates
public import ProtectiveWithdrawal.Cards.Closed.C_block_policy
public import ProtectiveWithdrawal.Cards.Closed.C_block_queue
public import ProtectiveWithdrawal.Cards.Closed.C_queue_sizes
public import ProtectiveWithdrawal.Cards.Closed.C_spacing

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_five_backlog : T_five_backlog := S_five_backlog_v1 C_shift_freq C_low_dates C_block_policy C_block_queue C_queue_sizes C_spacing

end ProtectiveWithdrawal.Cards
