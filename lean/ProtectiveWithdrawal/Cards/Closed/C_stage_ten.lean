module

public import ProtectiveWithdrawal.Cards.Solutions.S_stage_ten_v1
public import ProtectiveWithdrawal.Cards.Closed.C_count_from_corners
public import ProtectiveWithdrawal.Cards.Closed.C_checked_corners
public import ProtectiveWithdrawal.Cards.Closed.C_wide_boxes

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_stage_ten : T_stage_ten := S_stage_ten_v1 C_count_from_corners C_checked_corners C_wide_boxes

end ProtectiveWithdrawal.Cards
