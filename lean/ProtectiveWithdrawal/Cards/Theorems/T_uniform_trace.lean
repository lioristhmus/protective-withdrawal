module

public import ProtectiveWithdrawal.Cards.Definitions.D_erasure_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- A sufficient criterion for both uniform constructions in Appendix D.
A feasible mean discount, the payoff comparisons on successful omissions,
and a bound on the change in mean under a single successful deletion
suffice for the joint list and date condition in either individual model. -/
def T_uniform_trace : Prop :=
  ∀ (k a r : ℕ) (b : Bool) (δ η : ℝ) (H : ℕ),
    1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    0 < δ → δ < 1 → 0 ≤ η → δ ^ H < 1 →
    ∀ x : Finset (PWReader k) → ℝ,
    let U := fun A : Finset (PWReader k) => PWLists a true A
    let s := fun A => ((U A).card : ℝ)
    (∀ A, PWReport a (some b) A → PWOfferSuccess a A → δ ^ H ≤ x A ∧ x A ≤ 1) →
    (∀ (A B : Finset (PWReader k)) (j : Fin a),
      PWReport a (some b) A → PWReport a (some b) B → PWHides a A B j → PWOfferSuccess a B →
      (x B / s B) * (∑ S ∈ U B, (4 * (r : ℝ) - (PWCharge a S j : ℝ))) ≤
        (x A / s A) * (∑ S ∈ U A, (4 * (r : ℝ) - (PWCharge a S j : ℝ)))) →
    (∀ A, PWReport a (some b) A → PWOfferSuccess a A → ∀ e ∈ A,
      PWOfferSuccess a (A.erase e) → |x A - x (A.erase e)| ≤ η * (1 - δ ^ H)) →
    PWTraceOK k a r (some b) δ η H

end ProtectiveWithdrawal.Cards
