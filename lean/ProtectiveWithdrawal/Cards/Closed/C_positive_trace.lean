module

public import ProtectiveWithdrawal.Cards.Solutions.S_positive_trace_v1
public import ProtectiveWithdrawal.Cards.Closed.C_list_count
public import ProtectiveWithdrawal.Cards.Closed.C_uniform_trace
public import ProtectiveWithdrawal.Cards.Closed.C_offer_tools

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_positive_trace : T_positive_trace := S_positive_trace_v1 C_list_count C_uniform_trace C_offer_tools

end ProtectiveWithdrawal.Cards
