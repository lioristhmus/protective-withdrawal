module

public import ProtectiveWithdrawal.Cards.Solutions.S_five_v1
public import ProtectiveWithdrawal.Cards.Closed.C_shift_freq
public import ProtectiveWithdrawal.Cards.Closed.C_low_dates
public import ProtectiveWithdrawal.Cards.Closed.C_rate_need
public import ProtectiveWithdrawal.Cards.Closed.C_block_policy
public import ProtectiveWithdrawal.Cards.Closed.C_block_queue
public import ProtectiveWithdrawal.Cards.Closed.C_spacing
public import ProtectiveWithdrawal.Cards.Closed.C_exact_blocks

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_five : T_five := S_five_v1 C_shift_freq C_low_dates C_rate_need C_block_policy C_block_queue C_spacing C_exact_blocks

end ProtectiveWithdrawal.Cards
