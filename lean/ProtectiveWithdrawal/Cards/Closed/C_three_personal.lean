module

public import ProtectiveWithdrawal.Cards.Solutions.S_three_personal_v1
public import ProtectiveWithdrawal.Cards.Closed.C_shift_freq
public import ProtectiveWithdrawal.Cards.Closed.C_spacing
public import ProtectiveWithdrawal.Cards.Closed.C_oldest

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_three_personal : T_three_personal := S_three_personal_v1 C_shift_freq C_spacing C_oldest

end ProtectiveWithdrawal.Cards
