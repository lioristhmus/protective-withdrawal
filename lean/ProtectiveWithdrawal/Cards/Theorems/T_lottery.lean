module

public import ProtectiveWithdrawal.Cards.Definitions.D_registration_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- With all departments signing and positive values, a successful agreement
exists exactly when total value covers 2r. A public lottery assigning one whole
department per draw works for any positive distribution whose expected costs
are covered, and each department earns its value minus its expected cost. -/
def T_lottery : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    (∀ v : Fin a → ℝ, (∀ j, 0 < v j) →
      (PWHasAgreement k v Finset.univ ↔ 2 * (r : ℝ) ≤ ∑ j, v j)) ∧
    (∀ v p : Fin a → ℝ, (∀ j, 0 < p j) → (∑ j, p j) = 1 →
      (∀ j, 2 * (r : ℝ) * p j ≤ v j) →
      let S : Fin a → PWRegistration k a := fun i j => if j = i then PWDept k a j.val else ∅
      PWAgreement v Finset.univ p S ∧ ∀ j, PWRegExpected v p S j = v j - 2 * (r : ℝ) * p j)

end ProtectiveWithdrawal.Cards
