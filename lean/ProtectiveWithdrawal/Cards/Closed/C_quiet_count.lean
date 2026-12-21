module

public import ProtectiveWithdrawal.Cards.Solutions.S_quiet_count_v1
public import ProtectiveWithdrawal.Cards.Closed.C_quiet_boxes
public import ProtectiveWithdrawal.Cards.Closed.C_box_count
public import ProtectiveWithdrawal.Cards.Closed.C_quiet_data

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_quiet_count : T_quiet_count := S_quiet_count_v1 C_quiet_boxes C_box_count C_quiet_data

end ProtectiveWithdrawal.Cards
