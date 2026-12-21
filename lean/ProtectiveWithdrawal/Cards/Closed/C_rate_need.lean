module

public import ProtectiveWithdrawal.Cards.Solutions.S_rate_need_v1
public import ProtectiveWithdrawal.Cards.Closed.C_day_sum

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_rate_need : T_rate_need := S_rate_need_v1 C_day_sum

end ProtectiveWithdrawal.Cards
