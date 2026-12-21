module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1
public import Mathlib.Basic.ExistsUnique

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Sections 6.1 and 6.2 and Appendix B. Number arrivals and completed
checks separately in chronological order, starting at zero in each queue.
The cumulative inequalities hold exactly when each arrival has a unique
completion date with the same number in the next D rounds and each
completion has a unique corresponding arrival date in that window.
Replacing the queue test this way preserves the very same causal policy. -/
def T_fifo : Prop :=
  let onDay (f : ℕ → ℕ) (t j : ℕ) :=
    PWSum f t ≤ j ∧ j < PWSum f (t + 1)
  let fifo (D : ℕ) (A S : ℕ → ℕ) :=
    (∀ t j, onDay A t j → ∃! u, t + 1 ≤ u ∧ u ≤ t + D ∧ onDay S u j) ∧
    (∀ u j, onDay S u j → ∃! t, t + 1 ≤ u ∧ u ≤ t + D ∧ onDay A t j)
  (∀ D A S, PWExact D A S ↔ fifo D A S) ∧
  (∀ (k c g D : ℕ) (mode : Option ℕ) (A : PWReader k → Finset (PWReader k))
      (B rate : ℝ) (p : PWTaskPolicy k),
    PWSchedule c g mode A B rate (PWExact D) p ↔
      PWSchedule c g mode A B rate (fifo D) p)

end ProtectiveWithdrawal.Cards
