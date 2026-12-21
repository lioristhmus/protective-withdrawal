module

public import ProtectiveWithdrawal.Cards.Solutions.S_public_model_v1
public import ProtectiveWithdrawal.Cards.Closed.C_roster
public import ProtectiveWithdrawal.Cards.Closed.C_interval
public import ProtectiveWithdrawal.Cards.Closed.C_rotation

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_public_model : T_public_model := S_public_model_v1 C_roster C_interval C_rotation

end ProtectiveWithdrawal.Cards
