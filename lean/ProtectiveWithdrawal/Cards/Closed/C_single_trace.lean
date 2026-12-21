module

public import ProtectiveWithdrawal.Cards.Solutions.S_single_trace_v1
public import ProtectiveWithdrawal.Cards.Closed.C_list_count
public import ProtectiveWithdrawal.Cards.Closed.C_uniform_trace
public import ProtectiveWithdrawal.Cards.Closed.C_offer_tools

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_single_trace : T_single_trace := S_single_trace_v1 C_list_count C_uniform_trace C_offer_tools

end ProtectiveWithdrawal.Cards
