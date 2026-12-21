module

public import ProtectiveWithdrawal.Cards.Definitions.D_mechanism_v1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix C.4. Every feasible deadline satisfies both finite lower
bounds, for individual and single offers, with either list rule. The
sum starts at two and is empty when each group has just one member. -/
def T_harmonic : Prop :=
  ∀ (k a r : ℕ), 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    PWWidth r ≤ a → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ (single minimal : Bool) (H : ℕ), PWDelayOK k a r (some single) minimal δ H →
      let b := a / PWWidth r
      let c := (PWWidth r : ℝ) / (4 * (r : ℝ))
      let s := ∑ i ∈ Finset.Icc 2 b, 1 / (i : ℝ)
      c * s ≤ Real.log (1 / δ) * H ∧ c * (Real.log b - 1) ≤ c * s

end ProtectiveWithdrawal.Cards
