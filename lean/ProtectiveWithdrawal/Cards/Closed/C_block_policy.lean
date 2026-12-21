module

public import ProtectiveWithdrawal.Cards.Solutions.S_block_policy_v1
public import ProtectiveWithdrawal.Cards.Closed.C_pairing
public import ProtectiveWithdrawal.Cards.Closed.C_block_staff
public import ProtectiveWithdrawal.Cards.Closed.C_spacing

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_block_policy : T_block_policy := S_block_policy_v1 C_pairing C_block_staff C_spacing

end ProtectiveWithdrawal.Cards
