module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- One power-mean step of Appendix C.5. Child values in the unit interval
give a monotone parent value in the same interval. The nonnegative weights
transport child mass and the cost identity holds for costs supported on
positive children. The lower bound keeps a single child in the sum. -/
def T_power_mean : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ p : ℝ, 1 ≤ p →
    let F (f : Fin a → ℝ) := ((∑ i, (f i) ^ p) / (a : ℝ)) ^ (1 / p)
    let w (f : Fin a → ℝ) (i : Fin a) :=
      (F f) ^ (1 - p) * (f i) ^ (p - 1) / (a : ℝ)
    ∀ f : Fin a → ℝ, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
      0 ≤ F f ∧ F f ≤ 1 ∧ (∀ i, 0 ≤ w f i) ∧
      (∑ i, w f i * f i) = F f ∧
      (∀ i, f i * (a : ℝ) ^ (-(1 / p)) ≤ F f) ∧
      (∀ g : Fin a → ℝ, (∀ i, 0 ≤ g i) → (∀ i, g i ≤ f i) → F g ≤ F f) ∧
      (∀ c : Fin a → ℝ, (∀ i, f i = 0 → c i = 0) →
        (F f) ^ p / p - (F f) ^ (p - 1) * (∑ i, w f i * c i) =
          (∑ i, ((f i) ^ p / p - (f i) ^ (p - 1) * c i)) / (a : ℝ))

end ProtectiveWithdrawal.Cards
