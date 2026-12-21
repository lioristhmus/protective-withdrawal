module

public import ProtectiveWithdrawal.Cards.Solutions.S_indifference_v1
public import ProtectiveWithdrawal.Cards.Closed.C_offer_tools
public import ProtectiveWithdrawal.Cards.Closed.C_disc_mass

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_indifference : T_indifference := S_indifference_v1 C_offer_tools C_disc_mass

end ProtectiveWithdrawal.Cards
