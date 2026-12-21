module

public import ProtectiveWithdrawal.Cards.Definitions.D_erasure_v1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Theorem D.1 and Appendix D.1. Both models attain their least deadlines.
For arbitrary individual offers the two-sided estimate is uniform over the
unit interval, and the sharper lower bound holds for each fixed positive
exponent. For at most one offer per department the bounded error is uniform
over all tolerances at or above the stated power threshold. -/
def T_erasure : Prop :=
  ∀ r : ℕ, 3 ≤ r → r % 2 = 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
    let v := 4 * (r : ℝ)
    let K := (PWWidth r : ℝ)
    let lambda0 := Real.log (1 / δ)
    let ind (a : ℕ) (η : ℝ) := PWTrace a r PWOfferMode.individual δ η
    let single (a : ℕ) (η : ℝ) := PWTrace a r PWOfferMode.single δ η
    (∀ a : ℕ, 2 ≤ a → ∀ η : ℝ, 0 ≤ η →
      IsLeast {H | PWTraceOK (PWSize a r) a r PWOfferMode.individual δ η H} (ind a η) ∧
      IsLeast {H | PWTraceOK (PWSize a r) a r PWOfferMode.single δ η H} (single a η)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ a : ℕ, N ≤ a → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        let scale := Real.log a + PWTraceCutoff a η
        c * scale ≤ (ind a η : ℝ) ∧ (ind a η : ℝ) ≤ C * scale) ∧
    (∀ γ : ℝ, 0 < γ → ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ a : ℕ, N ≤ a →
        ((K - 1) / v + γ) * Real.log a - C ≤
          lambda0 * (ind a ((a : ℝ) ^ (-γ)) : ℝ)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ a : ℕ, N ≤ a → ∀ η : ℝ, (a : ℝ) ^ (-1 / v) ≤ η →
        |lambda0 * (single a η : ℝ) - (K / v) * Real.log a| ≤ C)

end ProtectiveWithdrawal.Cards
