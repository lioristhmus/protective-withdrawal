module

public import ProtectiveWithdrawal.Cards.Solutions.S_offer_tools_v1
public import ProtectiveWithdrawal.Cards.Closed.C_eligibility
public import ProtectiveWithdrawal.Cards.Closed.C_minimal_pool
public import ProtectiveWithdrawal.Cards.Closed.C_outside_count

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_offer_tools : T_offer_tools := S_offer_tools_v1 C_eligibility C_minimal_pool C_outside_count

end ProtectiveWithdrawal.Cards
