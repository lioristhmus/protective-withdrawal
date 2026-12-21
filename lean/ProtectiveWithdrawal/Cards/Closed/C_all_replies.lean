module

public import ProtectiveWithdrawal.Cards.Solutions.S_all_replies_v1
public import ProtectiveWithdrawal.Cards.Closed.C_pack_proof
public import ProtectiveWithdrawal.Cards.Closed.C_replies

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_all_replies : T_all_replies := S_all_replies_v1 C_pack_proof C_replies

end ProtectiveWithdrawal.Cards
