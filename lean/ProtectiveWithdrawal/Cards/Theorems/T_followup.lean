module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Theorem 6.1. With two-slot handovers, all readers eligible to ask for
breaks and one group refusal spacing L, a single causal policy meets a
uniform positive deadline exactly at feasible roster capacities and rates
at most k+1 minus 1/(2L). The minimum-capacity formulation also covers the
case when no finite capacity is feasible. -/
def T_followup : Prop :=
  ∀ (k g : ℕ) (A : PWReader k → Finset (PWReader k)) (B : ℝ) (L : ℕ) (rate : ℝ),
    1 ≤ k → 3 ≤ g → PWAllowable A → 1 ≤ L → 0 ≤ rate ∧ rate ≤ (k : ℝ) + 1 →
    let possible := ∃ D : ℕ, 1 ≤ D ∧ ∃ p : PWTaskPolicy k,
      PWSchedule 2 g (some L) A B rate (PWExact D) p
    let bound := rate ≤ (k : ℝ) + 1 - 1 / (2 * (L : ℝ))
    (possible ↔ (∃ B₀ : ℝ, B₀ ≤ B ∧ PWMinimum g Finset.univ A B₀) ∧ bound) ∧
    (possible ↔ PWFeasible g Finset.univ A B ∧ bound)

end ProtectiveWithdrawal.Cards
