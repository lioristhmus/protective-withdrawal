module

public import ProtectiveWithdrawal.Cards.Solutions.S_level_order_v1
public import ProtectiveWithdrawal.Cards.Closed.C_packed_stages
public import ProtectiveWithdrawal.Cards.Closed.C_terminal
public import ProtectiveWithdrawal.Cards.Closed.C_pack_proof

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_level_order : T_level_order := S_level_order_v1 C_packed_stages C_terminal C_pack_proof

end ProtectiveWithdrawal.Cards
