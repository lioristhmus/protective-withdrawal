module

public import ProtectiveWithdrawal.Cards.Solutions.S_arena_v1
public import ProtectiveWithdrawal.Cards.Closed.C_pack_proof

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_arena : T_arena := S_arena_v1 C_pack_proof

end ProtectiveWithdrawal.Cards
