module

public import ProtectiveWithdrawal.Cards.Solutions.S_exact_score_v1
public import ProtectiveWithdrawal.Cards.Closed.C_coherence
public import ProtectiveWithdrawal.Cards.Closed.C_plan_count

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_exact_score : T_exact_score := S_exact_score_v1 C_coherence C_plan_count

end ProtectiveWithdrawal.Cards
