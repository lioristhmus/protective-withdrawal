module

public import ProtectiveWithdrawal.Cards.Definitions.D_mechanism_v1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix C.5. Count exactly the nonincreasing positive charge profiles
with the prescribed cap and total, optionally counting the empty profile.
With either convention and either list rule, the rounded deadline admits
a truthful mechanism whose mean discount lies in the stated interval on
every feasible legal report. The least deadline is no larger. -/
def T_finite_tree : Prop :=
  ∀ r : ℕ, 3 ≤ r → r % 2 = 1 → ∀ countEmpty : Bool,
    ∃ U : Finset (List ℕ),
      (∀ qs, qs ∈ U ↔ qs.Pairwise (· ≥ ·) ∧ (∀ n ∈ qs, 1 ≤ n ∧ n ≤ 2 * r) ∧
        qs.sum ≤ PWWidth r ∧ (countEmpty = true ∨ qs ≠ [])) ∧
      1 ≤ U.card ∧
      ∀ a : ℕ, 2 ≤ a → ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ minimal : Bool,
        let k := PWSize a r
        let M := (U.card : ℝ)
        let c := (PWWidth r : ℝ) / (4 * (r : ℝ))
        let H := ⌈(c * Real.log a + Real.log M) / Real.log (1 / δ)⌉₊
        PWDelay a r PWOfferMode.individual minimal δ ≤ H ∧
        ∃ μ : PWMechanism k H, PWMechanismOK a r PWOfferMode.individual minimal δ μ ∧
          ∀ A, PWReport a PWOfferMode.individual A → PWOfferSuccess a A →
            let x := ∑ S, PWDiscounted δ (μ A) S
            (a : ℝ) ^ (-c) / M ≤ x ∧ x ≤ 1

end ProtectiveWithdrawal.Cards
