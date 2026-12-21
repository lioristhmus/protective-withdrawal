module

public import ProtectiveWithdrawal.Cards.Solutions.S_exact_trace_v1
public import ProtectiveWithdrawal.Cards.Closed.C_exact_score
public import ProtectiveWithdrawal.Cards.Closed.C_offer_tools

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_exact_trace : T_exact_trace := S_exact_trace_v1 C_exact_score C_offer_tools

end ProtectiveWithdrawal.Cards
