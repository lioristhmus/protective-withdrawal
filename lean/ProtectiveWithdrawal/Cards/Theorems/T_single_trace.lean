module

public import ProtectiveWithdrawal.Cards.Definitions.D_erasure_v1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix D.1. With at most one name per department, for every
tolerance at or above the power threshold, any deadline satisfying the
two stated discount bounds permits a truthful minimal-list mechanism
with the required joint law comparison. The constant depends only on r. -/
def T_single_trace : Prop :=
  ∀ r : ℕ, 3 ≤ r → r % 2 = 1 → ∃ C : ℝ, 2 ≤ C ∧
    ∀ k a : ℕ, 1 ≤ k → 2 ≤ a → 2 * k + 1 = r * (2 * a + 1) →
      ∀ δ η : ℝ, 0 < δ → δ < 1 → (a : ℝ) ^ (-1 / (4 * (r : ℝ))) ≤ η →
        ∀ H : ℕ, δ ^ H ≤ 1 / 2 →
          δ ^ H ≤ (C * (a : ℝ) ^ PWWidth r) ^ (-1 / (4 * (r : ℝ))) →
          PWTraceOK k a r PWOfferMode.single δ η H

end ProtectiveWithdrawal.Cards
