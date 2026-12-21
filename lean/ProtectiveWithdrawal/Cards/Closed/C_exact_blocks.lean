module

public import ProtectiveWithdrawal.Cards.Solutions.S_exact_blocks_v1
public import ProtectiveWithdrawal.Cards.Closed.C_realize

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_exact_blocks : T_exact_blocks := S_exact_blocks_v1 C_realize

end ProtectiveWithdrawal.Cards
