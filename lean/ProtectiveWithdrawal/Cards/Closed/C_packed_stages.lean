module

public import ProtectiveWithdrawal.Cards.Solutions.S_packed_stages_v1
public import ProtectiveWithdrawal.Cards.Closed.C_terminal
public import ProtectiveWithdrawal.Cards.Closed.C_pack_proof

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_packed_stages : T_packed_stages := S_packed_stages_v1 C_terminal C_pack_proof

end ProtectiveWithdrawal.Cards
