module

public import ProtectiveWithdrawal.Cards.Solutions.S_window_lift_v1
public import ProtectiveWithdrawal.Cards.Closed.C_rotation

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_window_lift : T_window_lift := S_window_lift_v1 C_rotation

end ProtectiveWithdrawal.Cards
