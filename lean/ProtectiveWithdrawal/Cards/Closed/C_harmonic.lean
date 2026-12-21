module

public import ProtectiveWithdrawal.Cards.Solutions.S_harmonic_v1
public import ProtectiveWithdrawal.Cards.Closed.C_bands
public import ProtectiveWithdrawal.Cards.Closed.C_disc_mass

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_harmonic : T_harmonic := S_harmonic_v1 C_bands C_disc_mass

end ProtectiveWithdrawal.Cards
