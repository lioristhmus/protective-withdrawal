module

public import ProtectiveWithdrawal.Cards.Solutions.S_uniform_blocks_v1
public import ProtectiveWithdrawal.Cards.Closed.C_shift_freq
public import ProtectiveWithdrawal.Cards.Closed.C_low_dates
public import ProtectiveWithdrawal.Cards.Closed.C_block_policy
public import ProtectiveWithdrawal.Cards.Closed.C_block_queue
public import ProtectiveWithdrawal.Cards.Closed.C_realize

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_uniform_blocks : T_uniform_blocks := S_uniform_blocks_v1 C_shift_freq C_low_dates C_block_policy C_block_queue C_realize

end ProtectiveWithdrawal.Cards
