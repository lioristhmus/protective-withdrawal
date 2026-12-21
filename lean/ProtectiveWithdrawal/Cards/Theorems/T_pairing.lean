module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix B.1 and B.4, in counts. From returns by original reader in each
source block, select the numbers assigned to doubles in the following block.
Through the current source block the input determines this selection. Exactly
half the returns, rounded down, are selected, with excess at most n − 1 for
each reader on every interval of complete source blocks. -/
def T_pairing : Prop :=
  ∀ n : ℕ, ∃ f : (ℕ → Fin n → ℕ) → ℕ → Fin n → ℕ,
    (∀ r r' j, (∀ u ≤ j, r u = r' u) → f r j = f r' j) ∧
    ∀ r, (∀ j, (∀ i, f r j i ≤ r j i) ∧ (∑ i, f r j i) = (∑ i, r j i) / 2) ∧
      ∀ i a b, a ≤ b →
        2 * (∑ j ∈ Finset.Ico a b, f r j i) ≤ (∑ j ∈ Finset.Ico a b, r j i) + (n - 1)

end ProtectiveWithdrawal.Cards
