module

public import ProtectiveWithdrawal.Cards.Definitions.D_erasure_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix D.1. With at least K departments, take K equal groups of
size m and leave the remainder silent. For either offer mode, every
admissible trace deadline obeys the combined discount bound below. -/
def T_group_trace : Prop :=
  ∀ (k a r : ℕ), 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    PWWidth r ≤ a → ∀ δ η : ℝ, 0 < δ → δ < 1 → 0 ≤ η →
    ∀ (b : Bool) (H : ℕ), PWTraceOK k a r (some b) δ η H →
      let v := 4 * r
      let K := PWWidth r
      let m := a / K
      let ρ := 1 - 1 / (v : ℝ)
      (δ ^ H) ^ v ≤ (ρ ^ (m - 1) + (v : ℝ) ^ 2 * η) ^ v *
        (2 / ((m : ℝ) + 1)) ^ (K - 1)

end ProtectiveWithdrawal.Cards
