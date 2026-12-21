module

public import ProtectiveWithdrawal.Cards.Definitions.D_offers_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix D. There is a simultaneous choice of minimal
lists and bounded natural scores on successful reports. Deletion preserving the chosen list as an
available subset preserves the choice and score. Each successful subreport
either keeps both or strictly raises the score. -/
def T_exact_score : Prop :=
  ∀ (k a r : ℕ), 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    ∃ L : Finset (PWReader k) → Finset (PWReader k),
    ∃ t : Finset (PWReader k) → ℕ,
    ∀ A, PWOfferSuccess a A →
      L A ∈ PWLists a true A ∧ t A ≤ (4 * r * a + 1) * 4 ^ r ∧
      ∀ B ⊆ A, PWOfferSuccess a B →
        (L A ⊆ B → L B = L A ∧ t B = t A) ∧
        (L B = L A ∧ t B = t A ∨ t A < t B)

end ProtectiveWithdrawal.Cards
