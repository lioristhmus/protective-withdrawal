module

public import ProtectiveWithdrawal.Cards.Solutions.S_stage_eleven_v1
public import ProtectiveWithdrawal.Cards.Closed.C_count_from_corners
public import ProtectiveWithdrawal.Cards.Closed.C_checked_corners
public import ProtectiveWithdrawal.Cards.Closed.C_small_boxes

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_stage_eleven : T_stage_eleven := S_stage_eleven_v1 C_count_from_corners C_checked_corners C_small_boxes

end ProtectiveWithdrawal.Cards
