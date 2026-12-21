module

public import ProtectiveWithdrawal.Cards.Solutions.S_delay_v1
public import ProtectiveWithdrawal.Cards.Closed.C_whole_log
public import ProtectiveWithdrawal.Cards.Closed.C_whole_policy
public import ProtectiveWithdrawal.Cards.Closed.C_two_offers
public import ProtectiveWithdrawal.Cards.Closed.C_band_log
public import ProtectiveWithdrawal.Cards.Closed.C_tree_policy

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_delay : T_delay := S_delay_v1 C_whole_log C_whole_policy C_two_offers C_band_log C_tree_policy

end ProtectiveWithdrawal.Cards
