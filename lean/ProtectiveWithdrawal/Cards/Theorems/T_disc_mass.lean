module

public import ProtectiveWithdrawal.Cards.Definitions.D_mechanism_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- On a feasible report, the attainable discounted masses are exactly the
nonnegative weights on permitted lists with total between δ^H and one. -/
def T_disc_mass : Prop :=
  ∀ (k a H : ℕ) (m : Bool) (δ : ℝ), 0 < δ → δ < 1 →
    ∀ A : Finset (PWReader k), PWOfferSuccess a A →
    (∀ p : PWLaw k H, PWLawOK a m A p →
      (∀ S, 0 ≤ PWDiscounted δ p S) ∧
      (∀ S, 0 < PWDiscounted δ p S → S ∈ PWLists a m A) ∧
      δ ^ H ≤ (∑ S, PWDiscounted δ p S) ∧ (∑ S, PWDiscounted δ p S) ≤ 1) ∧
    (∀ q : Finset (PWReader k) → ℝ, (∀ S, 0 ≤ q S) →
      (∀ S, 0 < q S → S ∈ PWLists a m A) →
      δ ^ H ≤ (∑ S, q S) → (∑ S, q S) ≤ 1 →
      ∃ p : PWLaw k H, PWLawOK a m A p ∧ PWDiscounted δ p = q)

end ProtectiveWithdrawal.Cards
