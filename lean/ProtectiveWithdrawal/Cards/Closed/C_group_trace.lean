module

public import ProtectiveWithdrawal.Cards.Solutions.S_group_trace_v1
public import ProtectiveWithdrawal.Cards.Closed.C_drop
public import ProtectiveWithdrawal.Cards.Closed.C_bands
public import ProtectiveWithdrawal.Cards.Closed.C_shrink
public import ProtectiveWithdrawal.Cards.Closed.C_disc_mass

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_group_trace : T_group_trace := S_group_trace_v1 C_drop C_bands C_shrink C_disc_mass

end ProtectiveWithdrawal.Cards
