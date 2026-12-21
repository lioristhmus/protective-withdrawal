module

public import ProtectiveWithdrawal.Cards.Solutions.S_day_sum_v1
public import ProtectiveWithdrawal.Cards.Closed.C_frequency

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_day_sum : T_day_sum := S_day_sum_v1 C_frequency

end ProtectiveWithdrawal.Cards
