module

public import ProtectiveWithdrawal.Cards.Solutions.S_trace_log_v1
public import ProtectiveWithdrawal.Cards.Closed.C_group_trace

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_trace_log : T_trace_log := S_trace_log_v1 C_group_trace

end ProtectiveWithdrawal.Cards
