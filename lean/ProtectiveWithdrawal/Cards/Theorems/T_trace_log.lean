module

public import ProtectiveWithdrawal.Cards.Definitions.D_erasure_v1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Both lower estimates in Theorem D.1 for every feasible individual
deadline. The first is uniform in the tolerance, including zero.
The second retains the leading coefficient for each fixed positive power. -/
def T_trace_log : Prop :=
  ∀ r : ℕ, 3 ≤ r → r % 2 = 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
    let v := 4 * (r : ℝ)
    let K := (PWWidth r : ℝ)
    let lambda0 := Real.log (1 / δ)
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ a : ℕ, N ≤ a → ∀ η : ℝ, 0 ≤ η → η ≤ 1 → ∀ H : ℕ,
        PWTraceOK (PWSize a r) a r PWOfferMode.individual δ η H →
          c * (Real.log a + PWTraceCutoff a η) ≤ (H : ℝ)) ∧
    (∀ γ : ℝ, 0 < γ → ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ a : ℕ, N ≤ a → ∀ H : ℕ,
        PWTraceOK (PWSize a r) a r PWOfferMode.individual δ ((a : ℝ) ^ (-γ)) H →
          ((K - 1) / v + γ) * Real.log a - C ≤ lambda0 * (H : ℝ))

end ProtectiveWithdrawal.Cards
