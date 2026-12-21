module

public import ProtectiveWithdrawal.Cards.Definitions.D_plan_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_offers_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix C.3. Every inclusion-minimal successful list has at most
4r − 2 names and is precisely the set selected by a coherent plan. -/
def T_width : Prop :=
  ∀ (k a r : ℕ), 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    ∀ A : Finset (PWReader k), PWMinimalList a A →
      A.card ≤ PWWidth r ∧ ∃ c : PWPlan a r, PWCoherent c ∧ PWSelected k c = A

end ProtectiveWithdrawal.Cards
