module

public import ProtectiveWithdrawal.Cards.Solutions.S_erasure_v1
public import ProtectiveWithdrawal.Cards.Closed.C_exact_trace
public import ProtectiveWithdrawal.Cards.Closed.C_positive_trace
public import ProtectiveWithdrawal.Cards.Closed.C_single_trace
public import ProtectiveWithdrawal.Cards.Closed.C_band_log
public import ProtectiveWithdrawal.Cards.Closed.C_trace_log

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_erasure : T_erasure := S_erasure_v1 C_exact_trace C_positive_trace C_single_trace C_band_log C_trace_log

end ProtectiveWithdrawal.Cards
