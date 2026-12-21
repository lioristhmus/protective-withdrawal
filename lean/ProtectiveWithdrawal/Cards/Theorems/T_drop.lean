module

public import ProtectiveWithdrawal.Cards.Definitions.D_erasure_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix D.1. In a successful subreport of the disjoint groups,
each group with at least two remaining names admits one deletion with
the stated discount bound. At zero tolerance the same name is certain
to have been selected before deletion. -/
def T_drop : Prop :=
  ∀ (k a r : ℕ), 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    ∀ δ η : ℝ, 0 < δ → δ < 1 → 0 ≤ η →
    ∀ (b : Bool) (H : ℕ) (μ : PWMechanism k H), PWMechanismOK a r (some b) true δ μ →
    PWErases a (some b) η μ →
    ∀ G : Fin (PWWidth r) → Finset (PWReader k),
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) →
      PWReport a PWOfferMode.single (Finset.univ.biUnion G) →
      (∀ A : Finset (PWReader k), A ⊆ Finset.univ.biUnion G →
        (PWOfferSuccess a A ↔ ∀ i, (A ∩ G i).Nonempty)) →
      ∀ A : Finset (PWReader k), A ⊆ Finset.univ.biUnion G → PWOfferSuccess a A →
      ∀ i, 2 ≤ (A ∩ G i).card →
        ∃ e ∈ A ∩ G i, (∑ S, PWDiscounted δ (μ (A.erase e)) S) ≤
          (1 - 1 / (4 * (r : ℝ))) * (∑ S, PWDiscounted δ (μ A) S) +
            (((A ∩ G i).card : ℝ) - 1) * η ∧
          (η = 0 → PWAbsent (μ A) e = 0)

end ProtectiveWithdrawal.Cards
