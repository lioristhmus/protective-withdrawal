module

public import ProtectiveWithdrawal.Cards.Definitions.D_mechanism_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix C.2, attainment. With two departments offering arbitrary
subsets and no minimality requirement, every deadline with terminal
discount at most three quarters permits a truthful mechanism. -/
def T_two_offers : Prop :=
  ∀ (k r : ℕ) (δ : ℝ) (H : ℕ),
    1 ≤ k → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * 2 + 1) →
    0 < δ → δ < 1 → δ ^ H ≤ 3 / 4 →
    PWDelayOK k 2 r PWOfferMode.individual false δ H

end ProtectiveWithdrawal.Cards
