module

public import ProtectiveWithdrawal.Cards.Definitions.D_mechanism_v1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendices C.4 and D.1. For at least K departments, every truthful
deadline satisfies the logarithmic lower bound, both for individual
offers and for at most one offer per department, with either list rule. -/
def T_band_log : Prop :=
  ∀ (k a r : ℕ), 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    PWWidth r ≤ a → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ (b m : Bool) (H : ℕ), PWDelayOK k a r (some b) m δ H →
      ((PWWidth r : ℝ) / (4 * (r : ℝ))) * (Real.log a - Real.log (2 * (PWWidth r : ℝ))) ≤
        Real.log (1 / δ) * H

end ProtectiveWithdrawal.Cards
