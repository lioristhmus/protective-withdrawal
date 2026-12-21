module

public import ProtectiveWithdrawal.Cards.Definitions.D_mechanism_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendices C.4 and D. Suppose the union is a legal single report
and a subreport succeeds exactly when it meets each disjoint group.
For either rule on minimality, a truthful mechanism on single or
individual offers obeys the product bound at every successful subreport. -/
def T_shrink : Prop :=
  ∀ (k a r : ℕ), 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ (b m : Bool) (H : ℕ) (μ : PWMechanism k H), PWMechanismOK a r (some b) m δ μ →
    ∀ G : Fin (PWWidth r) → Finset (PWReader k),
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) →
      PWReport a PWOfferMode.single (Finset.univ.biUnion G) →
      (∀ A : Finset (PWReader k), A ⊆ Finset.univ.biUnion G →
        (PWOfferSuccess a A ↔ ∀ i, (A ∩ G i).Nonempty)) →
      ∀ A : Finset (PWReader k), A ⊆ Finset.univ.biUnion G → PWOfferSuccess a A →
        (δ ^ H) ^ (4 * r) ≤ (∑ S, PWDiscounted δ (μ A) S) ^ (4 * r) *
          ∏ i, (2 : ℝ) / (((A ∩ G i).card : ℝ) + 1)

end ProtectiveWithdrawal.Cards
