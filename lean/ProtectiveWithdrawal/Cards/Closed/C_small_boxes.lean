module

public import ProtectiveWithdrawal.Cards.Solutions.S_small_boxes_v1
public import ProtectiveWithdrawal.Cards.Closed.C_box_count

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_small_boxes : T_small_boxes := S_small_boxes_v1 C_box_count

end ProtectiveWithdrawal.Cards
