module

public import ProtectiveWithdrawal.Cards.Solutions.S_followup_v1
public import ProtectiveWithdrawal.Cards.Closed.C_rate_need
public import ProtectiveWithdrawal.Cards.Closed.C_three
public import ProtectiveWithdrawal.Cards.Closed.C_eligibility
public import ProtectiveWithdrawal.Cards.Closed.C_general_deadline

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_followup : T_followup := S_followup_v1 C_rate_need C_three C_eligibility C_general_deadline

end ProtectiveWithdrawal.Cards
