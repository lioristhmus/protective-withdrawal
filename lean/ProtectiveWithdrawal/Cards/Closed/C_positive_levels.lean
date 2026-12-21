module

public import ProtectiveWithdrawal.Cards.Solutions.S_positive_levels_v1
public import ProtectiveWithdrawal.Cards.Closed.C_replies

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_positive_levels : T_positive_levels := S_positive_levels_v1 C_replies

end ProtectiveWithdrawal.Cards
