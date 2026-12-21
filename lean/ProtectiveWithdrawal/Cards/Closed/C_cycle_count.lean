module

public import ProtectiveWithdrawal.Cards.Solutions.S_cycle_count_v1
public import ProtectiveWithdrawal.Cards.Closed.C_periodic_count

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_cycle_count : T_cycle_count := S_cycle_count_v1 C_periodic_count

end ProtectiveWithdrawal.Cards
