module

public import ProtectiveWithdrawal.Cards.Solutions.S_upper_lift_v1
public import ProtectiveWithdrawal.Cards.Closed.C_upper_invariant
public import ProtectiveWithdrawal.Cards.Closed.C_outside_count

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_upper_lift : T_upper_lift := S_upper_lift_v1 C_upper_invariant C_outside_count

end ProtectiveWithdrawal.Cards
