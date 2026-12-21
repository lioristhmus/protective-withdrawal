module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Suppose that an allowance goes to a member of A every g rounds starting
at round zero. In the cycle model, L sums the loads at the two endpoints
of an edge. Each bounded nonnegative integer load L e rises by at
least 2k on receipt and drops by at most one otherwise. Then g times the
number of members is at least 2k + 1. -/
def T_periodic_count : Prop :=
  ∀ (H : Type) [DecidableEq H] (k g : ℕ) (A : Finset H)
    (holder : ℕ → H) (L : H → ℕ → ℕ) (B : ℕ),
    0 < g →
    (∀ e ∈ A, ∀ t, L e t + (2 * k + 1) * (if holder t = e then 1 else 0)
      ≤ L e (t + 1) + 1) →
    (∀ e ∈ A, ∀ t, L e t ≤ B) →
    (∀ j, holder (g * j) ∈ A) →
    2 * k + 1 ≤ g * A.card

end ProtectiveWithdrawal.Cards
