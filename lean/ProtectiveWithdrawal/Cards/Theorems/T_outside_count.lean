module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- In the departmental arrangement of §4.2, each department has twice
as many members as the outside pool and shares no member with it.
For each requester, the authorized outside count is one of the two
integers adjacent to half the odd number of blocks (Appendix A.1). -/
def T_outside_count : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    (PWOutside k a).card = r ∧
    (∀ j, j < a → (PWDept k a j).card = 2 * r ∧ Disjoint (PWOutside k a) (PWDept k a j)) ∧
    (∀ i, (PWAuth (PWOutside k a) i).card = r / 2 ∨
      (PWAuth (PWOutside k a) i).card = r / 2 + 1)

end ProtectiveWithdrawal.Cards
