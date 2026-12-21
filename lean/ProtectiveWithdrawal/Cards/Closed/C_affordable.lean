module

public import ProtectiveWithdrawal.Cards.Solutions.S_affordable_v1
public import ProtectiveWithdrawal.Cards.Closed.C_eligibility
public import ProtectiveWithdrawal.Cards.Closed.C_odd_pool
public import ProtectiveWithdrawal.Cards.Closed.C_outside_count
public import ProtectiveWithdrawal.Cards.Closed.C_single_gaps
public import ProtectiveWithdrawal.Cards.Closed.C_split_gaps
public import ProtectiveWithdrawal.Cards.Closed.C_block_weight

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_affordable : T_affordable := S_affordable_v1 C_eligibility C_odd_pool C_outside_count C_single_gaps C_split_gaps C_block_weight

end ProtectiveWithdrawal.Cards
