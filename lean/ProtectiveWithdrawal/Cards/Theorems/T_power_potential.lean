module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix C.5. At a node whose value rises from y to x, let d and c
be the respective discounted costs, vanishing at zero value, with d
nonnegative. If the power potential does not fall for exponent q, it
does not fall for any exponent p between one and q. -/
def T_power_potential : Prop :=
  ∀ p q x y c d : ℝ, 1 ≤ p → p ≤ q → 0 ≤ y → y ≤ x → 0 ≤ d →
    (y = 0 → d = 0) → (x = 0 → c = 0) →
    y ^ q / q - y ^ (q - 1) * d ≤ x ^ q / q - x ^ (q - 1) * c →
    y ^ p / p - y ^ (p - 1) * d ≤ x ^ p / p - x ^ (p - 1) * c

end ProtectiveWithdrawal.Cards
