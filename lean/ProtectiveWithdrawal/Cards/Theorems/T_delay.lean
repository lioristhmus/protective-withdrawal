module

public import ProtectiveWithdrawal.Cards.Definitions.D_mechanism_v1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Theorem C.1 and the limit in Section 5.1. All three least deadlines
are attained by truthful mechanisms. The whole-department formula gives
the individual deadline as well for two departments when minimality is
optional. The whole-department error bound is uniform in r. The two
individual bounds, with and without minimality, may depend on r and δ. -/
def T_delay : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    let lambda0 := Real.log (1 / δ)
    0 < lambda0 ∧
    ∃ Cw : ℝ, ∃ Nw : ℕ, 2 ≤ Nw ∧
    ∀ r : ℕ, 3 ≤ r → r % 2 = 1 →
      let whole (a : ℕ) := PWDelay a r PWOfferMode.whole false δ
      let ind (a : ℕ) (minimal : Bool) := PWDelay a r PWOfferMode.individual minimal δ
      (∀ a : ℕ, 2 ≤ a →
        IsLeast {H | PWDelayOK (PWSize a r) a r PWOfferMode.whole false δ H} (whole a) ∧
        (∀ minimal : Bool,
          IsLeast {H | PWDelayOK (PWSize a r) a r PWOfferMode.individual minimal δ H}
            (ind a minimal)) ∧
        whole a = ⌈(∑ s ∈ Finset.Icc 2 a, -Real.log (1 - 1 / (2 * (s : ℝ)))) / lambda0⌉₊) ∧
      whole 2 = ind 2 false ∧
      (∀ a : ℕ, Nw ≤ a → |lambda0 * (whole a : ℝ) - (1 / 2) * Real.log a| ≤ Cw) ∧
      (∃ Ci : ℝ, ∃ Ni : ℕ, 2 ≤ Ni ∧ ∀ a : ℕ, Ni ≤ a → ∀ minimal : Bool,
        |lambda0 * (ind a minimal : ℝ) - (1 - 1 / (2 * (r : ℝ))) * Real.log a| ≤ Ci) ∧
      Filter.Tendsto (fun a : ℕ => (ind a false : ℝ) / (whole a : ℝ))
        Filter.atTop (nhds (2 - 1 / (r : ℝ)))

end ProtectiveWithdrawal.Cards
