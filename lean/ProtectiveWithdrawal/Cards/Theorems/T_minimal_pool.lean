module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.2, minimum capacity. With all outside readers retained,
attaining minimum capacity 4k+1 requires at least 2r exceptions. At equality
the pools are precisely the ordered department pairs j ≤ h < a. There are
a(a+1)/2 such pools, with each occurrence of a department contributing r
members from that department. -/
def T_minimal_pool : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    let good := fun S : Finset (PWReader k) =>
      PWMinimum (2 * a + 1) Finset.univ (PWAuth S) ↑(4 * k + 1 : ℕ)
    (∀ S : Finset (PWReader k), PWOutside k a ⊆ S →
      (good S → 2 * r ≤ (S \ PWOutside k a).card) ∧
      ((good S ∧ (S \ PWOutside k a).card = 2 * r) ↔
        ∃ j h : ℕ, j ≤ h ∧ h < a ∧ S = PWPair k a j h)) ∧
    Nat.card {S : Finset (PWReader k) //
      PWOutside k a ⊆ S ∧ good S ∧ (S \ PWOutside k a).card = 2 * r} = a * (a + 1) / 2 ∧
    (∀ j h : ℕ, j ≤ h → h < a → ∀ i : ℕ, i < a →
      ((PWPair k a j h) ∩ (PWDept k a i)).card =
        (if i = j then r else 0) + (if i = h then r else 0))

end ProtectiveWithdrawal.Cards
