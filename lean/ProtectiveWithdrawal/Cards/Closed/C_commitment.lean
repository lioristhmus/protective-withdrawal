module

public import ProtectiveWithdrawal.Cards.Solutions.S_commitment_v1
public import ProtectiveWithdrawal.Cards.Closed.C_lottery
public import ProtectiveWithdrawal.Cards.Closed.C_mixed_zero
public import ProtectiveWithdrawal.Cards.Closed.C_unanimity

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_commitment : T_commitment := S_commitment_v1 C_lottery C_mixed_zero C_unanimity

end ProtectiveWithdrawal.Cards
