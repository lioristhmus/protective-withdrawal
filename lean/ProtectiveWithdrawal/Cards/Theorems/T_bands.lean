module

public import ProtectiveWithdrawal.Cards.Definitions.D_offers_v1
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendices C.4 and D. For arbitrary positive group sizes with sum at
most the department count, disjoint groups of offers form a legal single
report. Its successful subreports are exactly those meeting every group. -/
def T_bands : Prop :=
  ∀ (k a r : ℕ), 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    ∀ b : Fin (PWWidth r) → ℕ, (∀ i, 0 < b i) → (∑ i, b i) ≤ a →
      ∃ G : Fin (PWWidth r) → Finset (PWReader k),
        (∀ i, (G i).card = b i) ∧ (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
        PWReport a PWOfferMode.single (Finset.univ.biUnion G) ∧
        ∀ A : Finset (PWReader k), A ⊆ Finset.univ.biUnion G →
          (PWOfferSuccess a A ↔ ∀ i, (A ∩ G i).Nonempty)

end ProtectiveWithdrawal.Cards
