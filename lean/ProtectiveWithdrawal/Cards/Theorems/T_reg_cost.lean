module

public import ProtectiveWithdrawal.Cards.Definitions.D_registration_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- In §§4.1–4.2, each legal registration is recovered by restricting the
pool to its department. The total cost counts the non-outside readers.
Success costs at least 2r. At equality two department indices, possibly
equal, contribute r each. Assigning a single department in full and all
other departments the empty list always succeeds and costs that department 2r. -/
def T_reg_cost : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    (∀ S : PWRegistration k a, PWRegLegal S →
      (PWRegPool S \ PWOutside k a).card = ∑ j, (S j).card ∧
      (∀ j, PWRegPool S ∩ PWDept k a j.val = S j) ∧
      (PWRegSuccess S → 2 * r ≤ (∑ j, (S j).card) ∧
        ((∑ j, (S j).card) = 2 * r → ∃ u v : Fin a, u ≤ v ∧
          ∀ j, (S j).card = (if j = u then r else 0) + (if j = v then r else 0)))) ∧
    (∀ i : Fin a,
      let S : PWRegistration k a := fun j => if j = i then PWDept k a j.val else ∅
      PWRegLegal S ∧ PWRegSuccess S ∧ ∀ j, (S j).card = if j = i then 2 * r else 0)

end ProtectiveWithdrawal.Cards
