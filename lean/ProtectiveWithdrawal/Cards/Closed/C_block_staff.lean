module

public import ProtectiveWithdrawal.Cards.Solutions.S_block_staff_v1
public import ProtectiveWithdrawal.Cards.Closed.C_shift_freq
public import ProtectiveWithdrawal.Cards.Closed.C_tokens
public import ProtectiveWithdrawal.Cards.Closed.C_day_layout

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_block_staff : T_block_staff := S_block_staff_v1 C_shift_freq C_tokens C_day_layout

end ProtectiveWithdrawal.Cards
