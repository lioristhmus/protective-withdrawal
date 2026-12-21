module

public import ProtectiveWithdrawal.Cards.Solutions.S_quiet_fixed_v1
public import ProtectiveWithdrawal.Cards.Closed.C_quiet_boxes

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_quiet_fixed : T_quiet_fixed := S_quiet_fixed_v1 C_quiet_boxes

end ProtectiveWithdrawal.Cards
