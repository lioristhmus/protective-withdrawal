module

public import ProtectiveWithdrawal.Cards.Solutions.S_three_v1
public import ProtectiveWithdrawal.Cards.Closed.C_shift_freq
public import ProtectiveWithdrawal.Cards.Closed.C_low_dates
public import ProtectiveWithdrawal.Cards.Closed.C_three_personal
public import ProtectiveWithdrawal.Cards.Closed.C_three_common
public import ProtectiveWithdrawal.Cards.Closed.C_oldest
public import ProtectiveWithdrawal.Cards.Closed.C_realize

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_three : T_three := S_three_v1 C_shift_freq C_low_dates C_three_personal C_three_common C_oldest C_realize

end ProtectiveWithdrawal.Cards
