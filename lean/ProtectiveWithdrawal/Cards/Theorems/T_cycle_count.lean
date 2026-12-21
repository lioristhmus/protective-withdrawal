module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- On the clockwise cycle of size 2k + 1, readers at odd distance from
the allowance holder rest. Work adds k and a break removes up to k + 1.
If all loads stay bounded and each round g * j has its holder in a fixed
set A, then g times the size of A is at least 2k + 1. No initial load
condition is needed. -/
def T_cycle_count : Prop :=
  ∀ (k g : ℕ) (A : Finset (Fin (2 * k + 1)))
    (holder : ℕ → Fin (2 * k + 1)) (X : ℕ → Fin (2 * k + 1) → ℕ) (B : ℕ),
    1 ≤ k → 3 ≤ g →
    let dist (e i : Fin (2 * k + 1)) :=
      if e.val ≤ i.val then i.val - e.val else i.val + (2 * k + 1) - e.val
    (∀ t i, X (t + 1) i = X t i + k -
      (if dist (holder t) i % 2 = 1 then 2 * k + 1 else 0)) →
    (∀ t i, X t i ≤ B) →
    (∀ j, holder (g * j) ∈ A) →
    2 * k + 1 ≤ g * A.card

end ProtectiveWithdrawal.Cards
