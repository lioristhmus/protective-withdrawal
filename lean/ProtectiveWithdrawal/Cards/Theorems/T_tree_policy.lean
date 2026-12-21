module

public import ProtectiveWithdrawal.Cards.Definitions.D_mechanism_v1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix C.5. For odd r at least three a constant depending only on r
gives a sufficient discount threshold for individual offers. Both the
unrestricted and inclusion-minimal rules permit the same deadline. -/
def T_tree_policy : Prop :=
  ∀ r : ℕ, 3 ≤ r → r % 2 = 1 →
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ k a : ℕ, 1 ≤ k → 2 ≤ a → 2 * k + 1 = r * (2 * a + 1) →
        ∀ δ : ℝ, 0 < δ → δ < 1 →
          ∀ H : ℕ, δ ^ H ≤ (a : ℝ) ^ (-((PWWidth r : ℝ) / (4 * (r : ℝ)))) / M →
            ∀ m : Bool, PWDelayOK k a r PWOfferMode.individual m δ H

end ProtectiveWithdrawal.Cards
