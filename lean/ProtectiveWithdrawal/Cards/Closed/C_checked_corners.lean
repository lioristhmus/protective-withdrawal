module

public import ProtectiveWithdrawal.Cards.Solutions.S_checked_corners_v1
public import ProtectiveWithdrawal.Cards.Closed.C_positive_levels
public import ProtectiveWithdrawal.Cards.Closed.C_level_order
public import ProtectiveWithdrawal.Cards.Closed.C_negative_sound
public import ProtectiveWithdrawal.Cards.Closed.C_negative_rows

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_checked_corners : T_checked_corners := S_checked_corners_v1 C_positive_levels C_level_order C_negative_sound C_negative_rows

end ProtectiveWithdrawal.Cards
