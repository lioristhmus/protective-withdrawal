module

public import ProtectiveWithdrawal.Cards.Solutions.S_spread_load_v1
public import ProtectiveWithdrawal.Cards.Closed.C_interval

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_spread_load : T_spread_load := S_spread_load_v1 C_interval

end ProtectiveWithdrawal.Cards
