module

public import ProtectiveWithdrawal.Cards.Definitions.D_erasure_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix D. In either individual reporting model, spacing scores by
any number of days that at least halves the discount gives a feasible
deadline for every nonnegative tolerance, including zero. -/
def T_exact_trace : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    ∀ δ η : ℝ, 0 < δ → δ < 1 → 0 ≤ η → ∀ d : ℕ, δ ^ d ≤ 1 / 2 →
    ∀ b : Bool, PWTraceOK k a r (some b) δ η (d * ((4 * r * a + 1) * 4 ^ r))

end ProtectiveWithdrawal.Cards
