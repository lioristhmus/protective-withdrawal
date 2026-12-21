module

public import ProtectiveWithdrawal.Cards.Definitions.D_mechanism_v1
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix C.1. With whole departments and unrestricted successful lists,
the product bound characterizes all attainable deadlines. It is necessary
also with individual names, with or without inclusion-minimality. -/
def T_whole_policy : Prop :=
  ∀ (k a r : ℕ) (δ : ℝ) (H : ℕ),
    1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    0 < δ → δ < 1 →
    (PWDelayOK k a r PWOfferMode.whole false δ H ↔
      δ ^ H ≤ ∏ s ∈ Finset.Icc 2 a, (1 - 1 / (2 * (s : ℝ)))) ∧
    (∀ m : Bool, PWDelayOK k a r PWOfferMode.individual m δ H →
      δ ^ H ≤ ∏ s ∈ Finset.Icc 2 a, (1 - 1 / (2 * (s : ℝ))))

end ProtectiveWithdrawal.Cards
