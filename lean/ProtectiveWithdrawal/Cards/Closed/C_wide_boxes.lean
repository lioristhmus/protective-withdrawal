module

public import ProtectiveWithdrawal.Cards.Solutions.S_wide_boxes_v1
public import ProtectiveWithdrawal.Cards.Closed.C_wide_count
public import ProtectiveWithdrawal.Cards.Closed.C_wide_masks
public import ProtectiveWithdrawal.Cards.Closed.C_wide_a
public import ProtectiveWithdrawal.Cards.Closed.C_wide_b
public import ProtectiveWithdrawal.Cards.Closed.C_wide_c
public import ProtectiveWithdrawal.Cards.Closed.C_wide_d
public import ProtectiveWithdrawal.Cards.Closed.C_wide_e

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_wide_boxes : T_wide_boxes := S_wide_boxes_v1 C_wide_count C_wide_masks C_wide_a C_wide_b C_wide_c C_wide_d C_wide_e

end ProtectiveWithdrawal.Cards
