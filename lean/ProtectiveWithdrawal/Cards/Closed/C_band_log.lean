module

public import ProtectiveWithdrawal.Cards.Solutions.S_band_log_v1
public import ProtectiveWithdrawal.Cards.Closed.C_bands
public import ProtectiveWithdrawal.Cards.Closed.C_shrink
public import ProtectiveWithdrawal.Cards.Closed.C_disc_mass

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_band_log : T_band_log := S_band_log_v1 C_bands C_shrink C_disc_mass

end ProtectiveWithdrawal.Cards
