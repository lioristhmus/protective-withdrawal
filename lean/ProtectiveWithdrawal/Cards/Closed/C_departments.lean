module

public import ProtectiveWithdrawal.Cards.Solutions.S_departments_v1
public import ProtectiveWithdrawal.Cards.Closed.C_eligibility
public import ProtectiveWithdrawal.Cards.Closed.C_odd_pool
public import ProtectiveWithdrawal.Cards.Closed.C_three_residues
public import ProtectiveWithdrawal.Cards.Closed.C_outside_count

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_departments : T_departments := S_departments_v1 C_eligibility C_odd_pool C_three_residues C_outside_count

end ProtectiveWithdrawal.Cards
