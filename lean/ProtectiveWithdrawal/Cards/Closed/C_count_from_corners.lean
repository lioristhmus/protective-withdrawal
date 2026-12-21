module

public import ProtectiveWithdrawal.Cards.Solutions.S_count_from_corners_v1
public import ProtectiveWithdrawal.Cards.Closed.C_packed_stages
public import ProtectiveWithdrawal.Cards.Closed.C_terminal

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_count_from_corners : T_count_from_corners := S_count_from_corners_v1 C_packed_stages C_terminal

end ProtectiveWithdrawal.Cards
