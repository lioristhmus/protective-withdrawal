module

public import ProtectiveWithdrawal.Cards.Solutions.S_discount_policy_v1
public import ProtectiveWithdrawal.Cards.Closed.C_disc_mass
public import ProtectiveWithdrawal.Cards.Closed.C_offer_tools

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_discount_policy : T_discount_policy := S_discount_policy_v1 C_disc_mass C_offer_tools

end ProtectiveWithdrawal.Cards
