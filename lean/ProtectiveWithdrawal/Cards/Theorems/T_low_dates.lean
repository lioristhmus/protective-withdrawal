module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Arrival calendars in Appendix B. Each aligned block has m distinguished
dates on which at most k claims arrive, with at most k+1 elsewhere. At rate
29/10 the low dates are exactly the multiples of ten. Rates up to 3/2
give at most two arrivals in one day and three in any two consecutive days. -/
def T_low_dates : Prop :=
  (∀ (k L m : ℕ) (rate : ℝ), 1 ≤ k → 1 ≤ L → 1 ≤ m → 0 ≤ rate →
    rate ≤ (k : ℝ) + 1 - 1 / (2 * (L : ℝ)) →
    let T := 2 * L * m
    ∀ j : ℕ, ∃ low : Finset ℕ, low ⊆ Finset.range T ∧ low.card = m ∧
      ∀ u < T, PWDemand rate (j * T + u) ≤ (if u ∈ low then k else k + 1)) ∧
  (∀ t : ℕ, PWDemand (29 / 10) t = (if t % 10 = 0 then 2 else 3)) ∧
  (∀ rate : ℝ, 0 ≤ rate → rate ≤ 3 / 2 → ∀ t : ℕ,
    PWDemand rate t ≤ 2 ∧ PWDemand rate t + PWDemand rate (t + 1) ≤ 3)

end ProtectiveWithdrawal.Cards
