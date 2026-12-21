module

public import ProtectiveWithdrawal.Cards.Definitions.D_registration_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- In the equal-value case of Theorem 4.1, every successful agreement
requires all signatures. Every legal profile within the individual
budgets fails, including every possible draw from such actions. -/
def T_unanimity : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    a = r → ∀ ε : ℝ, 0 < ε → ε < 1 / ((a : ℝ) - 1) →
    let v : Fin a → ℝ := fun _ => 2 + ε
    (∀ J : Finset (Fin a), PWHasAgreement k v J → J = Finset.univ) ∧
    (∀ S : PWRegistration k a, PWRegLegal S →
      (∀ j, ((S j).card : ℝ) ≤ v j) → ¬PWRegSuccess S)

end ProtectiveWithdrawal.Cards
