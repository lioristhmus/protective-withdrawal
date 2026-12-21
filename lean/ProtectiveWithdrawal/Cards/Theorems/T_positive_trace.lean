module

public import ProtectiveWithdrawal.Cards.Definitions.D_erasure_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix D, positive tolerance. In the individual-offer model a
deadline whose discount is at most η / (C a^K) admits the required
joint-law guarantee. The same C works for every a, δ and positive
tolerance in the unit interval. -/
def T_positive_trace : Prop :=
  ∀ r : ℕ, 3 ≤ r → r % 2 = 1 → ∃ C : ℝ, 2 ≤ C ∧
    ∀ k a : ℕ, 1 ≤ k → 2 ≤ a → 2 * k + 1 = r * (2 * a + 1) →
      ∀ δ η : ℝ, 0 < δ → δ < 1 → 0 < η → η ≤ 1 →
        ∀ H : ℕ, δ ^ H ≤ η / (C * (a : ℝ) ^ PWWidth r) →
          PWTraceOK k a r PWOfferMode.individual δ η H

end ProtectiveWithdrawal.Cards
