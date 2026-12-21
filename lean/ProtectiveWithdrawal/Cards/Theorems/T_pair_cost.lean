module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Count distinct pools obtained by adding residues 2j and 2h+1 to
the outside readers for j ≤ h < a. In any department i, each occurrence
of i in the ordered pair contributes r readers to the pool. -/
def T_pair_cost : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    Nat.card {S : Finset (PWReader k) // ∃ j h : ℕ, j ≤ h ∧ h < a ∧ S = PWPair k a j h} =
      a * (a + 1) / 2 ∧
    (∀ j h : ℕ, j ≤ h → h < a → ∀ i : ℕ, i < a →
      ((PWPair k a j h) ∩ (PWDept k a i)).card =
        (if i = j then r else 0) + (if i = h then r else 0))

end ProtectiveWithdrawal.Cards
