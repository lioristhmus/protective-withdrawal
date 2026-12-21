module

public import ProtectiveWithdrawal.Cards.Definitions.D_registration_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- If all legal profiles within individual budgets fail, the unique pure
equilibrium registers nobody. A positive normalized finite mixture is an
equilibrium exactly when every action in every support registers nobody. -/
def T_mixed_zero : Prop :=
  ∀ k a : ℕ, ∀ v : Fin a → ℝ, (∀ j, 0 < v j) →
    (∀ S : PWRegistration k a, PWRegLegal S → (∀ j, ((S j).card : ℝ) ≤ v j) →
      ¬ PWRegSuccess S) →
    PWRegPureNash v (fun _ => (∅ : Finset (PWReader k))) ∧
    (∀ S : PWRegistration k a, PWRegPureNash v S → ∀ j, S j = ∅) ∧
    (∀ (m : Fin a → ℕ) (w : ∀ j, Fin (m j) → ℝ)
      (x : ∀ j, Fin (m j) → Finset (PWReader k)),
      (∀ j i, 0 < w j i) → (∀ j, (∑ i, w j i) = 1) →
      (PWRegMixedNash v w x ↔ ∀ j i, x j i = ∅))

end ProtectiveWithdrawal.Cards
