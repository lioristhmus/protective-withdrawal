module

public import ProtectiveWithdrawal.Cards.Solutions.S_terminal_v1
public import ProtectiveWithdrawal.Cards.Closed.C_pack_proof
public import ProtectiveWithdrawal.Cards.Closed.C_depth_barrier

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_terminal : T_terminal := S_terminal_v1 C_pack_proof C_depth_barrier

end ProtectiveWithdrawal.Cards
