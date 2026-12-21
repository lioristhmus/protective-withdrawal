module

public import ProtectiveWithdrawal.Cards.Solutions.S_exact_names_v1
public import ProtectiveWithdrawal.Cards.Closed.C_offer_tools
public import ProtectiveWithdrawal.Cards.Closed.C_outside_count
public import ProtectiveWithdrawal.Cards.Closed.C_width
public import ProtectiveWithdrawal.Cards.Closed.C_uniform_trace

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_exact_names : T_exact_names := S_exact_names_v1 C_offer_tools C_outside_count C_width C_uniform_trace

end ProtectiveWithdrawal.Cards
