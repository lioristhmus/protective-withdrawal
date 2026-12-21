module

public import ProtectiveWithdrawal.Cards.Solutions.S_three_low_v1
public import ProtectiveWithdrawal.Cards.Closed.C_shift_freq

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_three_low : T_three_low := S_three_low_v1 C_shift_freq

end ProtectiveWithdrawal.Cards
