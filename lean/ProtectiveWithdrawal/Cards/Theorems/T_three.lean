module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix B.3. With three readers at any feasible roster capacity and
rate from zero through 3/2, one causal policy provides exact service within
21 days, allowing a refusal every day. -/
def T_three : Prop :=
  ∀ (g : ℕ) (A : PWReader 1 → Finset (PWReader 1)) (B rate : ℝ),
    3 ≤ g → PWAllowable A → PWFeasible g Finset.univ A B →
    0 ≤ rate → rate ≤ 3 / 2 →
    ∃ p : PWTaskPolicy 1, PWSchedule 2 g (some 1) A B rate (PWExact 21) p

end ProtectiveWithdrawal.Cards
