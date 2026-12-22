module

public import ProtectiveWithdrawal.Cards.Solutions.S_single_lower_v1
public import ProtectiveWithdrawal.Cards.Closed.C_erasure
public import ProtectiveWithdrawal.Cards.Closed.C_band_log
public import ProtectiveWithdrawal.Cards.Closed.C_group_trace

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_single_lower : T_single_lower := S_single_lower_v1 C_erasure C_band_log C_group_trace

end ProtectiveWithdrawal.Cards
