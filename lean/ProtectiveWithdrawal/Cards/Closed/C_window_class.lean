module

public import ProtectiveWithdrawal.Cards.Solutions.S_window_class_v1
public import ProtectiveWithdrawal.Cards.Closed.C_odd_pool
public import ProtectiveWithdrawal.Cards.Closed.C_pool_blocks
public import ProtectiveWithdrawal.Cards.Closed.C_three_residues

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_window_class : T_window_class := S_window_class_v1 C_odd_pool C_pool_blocks C_three_residues

end ProtectiveWithdrawal.Cards
