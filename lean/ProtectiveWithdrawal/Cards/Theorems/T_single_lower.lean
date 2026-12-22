module

public import ProtectiveWithdrawal.Cards.Definitions.D_erasure_v1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix D.1, lower bounds under the one-offer restriction.
The least deadline satisfies the band estimate at every nonnegative
tolerance, the uniform lower bound including zero on the unit interval,
and the sharper leading coefficient for every fixed positive power. -/
def T_single_lower : Prop :=
  ∀ r : ℕ, 3 ≤ r → r % 2 = 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
    let v := 4 * (r : ℝ)
    let K := (PWWidth r : ℝ)
    let lambda0 := Real.log (1 / δ)
    let single (a : ℕ) (η : ℝ) := PWTrace a r PWOfferMode.single δ η
    (∀ a : ℕ, PWWidth r ≤ a → ∀ η : ℝ, 0 ≤ η →
      K / v * (Real.log a - Real.log (2 * K)) ≤ lambda0 * (single a η : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ a : ℕ, N ≤ a → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        c * (Real.log a + PWTraceCutoff a η) ≤ (single a η : ℝ)) ∧
    (∀ γ : ℝ, 0 < γ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : ℕ, PWWidth r ≤ a →
        ((K - 1) / v + γ) * Real.log a - C ≤
          lambda0 * (single a ((a : ℝ) ^ (-γ)) : ℝ))

end ProtectiveWithdrawal.Cards
