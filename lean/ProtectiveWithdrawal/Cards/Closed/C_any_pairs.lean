module

public import ProtectiveWithdrawal.Cards.Solutions.S_any_pairs_v1
public import ProtectiveWithdrawal.Cards.Closed.C_affordable
public import ProtectiveWithdrawal.Cards.Closed.C_outside_count

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_any_pairs : T_any_pairs := S_any_pairs_v1 C_affordable C_outside_count

end ProtectiveWithdrawal.Cards
