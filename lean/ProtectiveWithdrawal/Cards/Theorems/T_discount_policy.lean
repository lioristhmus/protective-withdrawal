module

public import ProtectiveWithdrawal.Cards.Definitions.D_mechanism_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix C.1. A truthful mechanism with deadline H exists exactly when
each feasible legal report can be assigned nonnegative discounted masses on
allowed lists, of total in [δ^H,1], satisfying the payoff comparisons for
legal omissions that preserve feasibility. This covers both list rules. -/
def T_discount_policy : Prop :=
  ∀ (k a r : ℕ) (mode : PWOfferMode) (m : Bool) (δ : ℝ) (H : ℕ),
    1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    0 < δ → δ < 1 →
    (PWDelayOK k a r mode m δ H ↔
      ∃ q : Finset (PWReader k) → Finset (PWReader k) → ℝ,
        (∀ A, PWReport a mode A → PWOfferSuccess a A →
          (∀ S, 0 ≤ q A S) ∧
          (∀ S, 0 < q A S → S ∈ PWLists a m A) ∧
          δ ^ H ≤ (∑ S, q A S) ∧ (∑ S, q A S) ≤ 1) ∧
        ∀ (A B : Finset (PWReader k)) (j : Fin a),
          PWReport a mode A → PWReport a mode B → PWHides a A B j → PWOfferSuccess a B →
          (∑ S, q B S * (4 * (r : ℝ) - (PWCharge a S j : ℝ))) ≤
            ∑ S, q A S * (4 * (r : ℝ) - (PWCharge a S j : ℝ)))

end ProtectiveWithdrawal.Cards
