module

public import ProtectiveWithdrawal.Cards.Solutions.S_uniform_trace_v1
public import ProtectiveWithdrawal.Cards.Closed.C_offer_tools

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_uniform_trace : T_uniform_trace := S_uniform_trace_v1 C_offer_tools

end ProtectiveWithdrawal.Cards
