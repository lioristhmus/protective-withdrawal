module

public import ProtectiveWithdrawal.Cards.Solutions.S_shrink_v1
public import ProtectiveWithdrawal.Cards.Closed.C_disc_mass

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_shrink : T_shrink := S_shrink_v1 C_disc_mass

end ProtectiveWithdrawal.Cards
