module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Necessity in Theorem 6.1. Any causal schedule with two-slot handovers
and a common positive deadline supplies a feasible roster at the same
capacity and obeys the rate bound. For five readers at rate 29/10 and
spacings 3 and 5, even a deadline of one is impossible for all A and B. -/
def T_rate_need : Prop :=
  (∀ (k g : ℕ) (A : PWReader k → Finset (PWReader k)) (B : ℝ) (L : ℕ) (rate : ℝ),
    1 ≤ k → 3 ≤ g → PWAllowable A → 1 ≤ L → 0 ≤ rate ∧ rate ≤ (k : ℝ) + 1 →
    ∀ D : ℕ, 1 ≤ D → ∀ p : PWTaskPolicy k,
      PWSchedule 2 g (some L) A B rate (PWExact D) p →
      PWFeasible g Finset.univ A B ∧ rate ≤ (k : ℝ) + 1 - 1 / (2 * (L : ℝ))) ∧
  ∀ (A : PWReader 2 → Finset (PWReader 2)) (B : ℝ) (p : PWTaskPolicy 2),
    ¬ PWSchedule 2 3 (some 5) A B (29 / 10) (PWExact 1) p

end ProtectiveWithdrawal.Cards
