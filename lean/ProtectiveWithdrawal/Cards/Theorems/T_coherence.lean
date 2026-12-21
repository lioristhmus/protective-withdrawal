module

public import ProtectiveWithdrawal.Cards.Definitions.D_offers_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_plan_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix C.3. Adjoining the fixed readers gives success exactly when
the offered names contain two ordered even-odd pairs in each block satisfying
the within-block and cyclic comparisons. The pairs may overlap. -/
def T_coherence : Prop :=
  ∀ (k a r : ℕ), 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    ∀ A : Finset (PWReader k), PWOfferSuccess a A ↔
      ∃ c : PWPlan a r, PWCoherent c ∧ PWSelected k c ⊆ A

end ProtectiveWithdrawal.Cards
