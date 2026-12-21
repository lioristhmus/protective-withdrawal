module

public import ProtectiveWithdrawal.Cards.Definitions.D_offers_v1
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- In §5.1 and Appendices C and D the window test is equivalent to the
minimum capacity guarantee. Success persists when adding names and yields
a minimal successful sublist. For lists of departmental names the charges
sum to the list size, each charge is at most 2r, and success requires at
least 2r names. Each whole department is itself such a successful list. -/
def T_offer_tools : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    (∀ S : Finset (PWReader k), PWOfferSuccess a S ↔
      PWMinimum (2 * a + 1) Finset.univ (PWAuth (PWOutside k a ∪ S)) ↑(4 * k + 1 : ℕ)) ∧
    (∀ S T : Finset (PWReader k), S ⊆ T → PWOfferSuccess a S → PWOfferSuccess a T) ∧
    (∀ A : Finset (PWReader k), PWOfferSuccess a A → ∃ S ⊆ A, PWMinimalList a S) ∧
    (∀ S : Finset (PWReader k), S ⊆ PWNames k a →
      (∑ j, PWCharge a S j) = S.card ∧ (∀ j, PWCharge a S j ≤ 2 * r) ∧
      (PWOfferSuccess a S → 2 * r ≤ S.card)) ∧
    (∀ j : Fin a, PWDept k a j.val ⊆ PWNames k a ∧ PWOfferSuccess a (PWDept k a j.val))

end ProtectiveWithdrawal.Cards
