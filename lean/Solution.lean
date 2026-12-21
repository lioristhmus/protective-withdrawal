module

public import ProtectiveWithdrawal.Cards.Closed.C_eligibility

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- A count test for the existence of a uniform finite capacity, attainment
and an upper bound for any requester set, and a sharp lower bound with its
window criterion when every reader may ask. -/
theorem recurring_relief :
  ∀ (k g : ℕ) (A : PWReader k → Finset (PWReader k)),
    1 ≤ k → 3 ≤ g → PWAllowable A →
    (∀ R : Finset (PWReader k),
      ((∃ B : ℝ, PWFeasible g R A B) ↔ ∀ i ∈ R, 2 * k + 1 ≤ g * (A i).card) ∧
      ((∃ B : ℝ, PWFeasible g R A B) →
        ∃ B : ℝ, PWMinimum g R A B ∧ B ≤ ((4 * k * (k + 1) : ℕ) : ℝ))) ∧
    (∀ B : ℝ, PWMinimum g Finset.univ A B → ((4 * k + 1 : ℕ) : ℝ) ≤ B) ∧
    (PWMinimum g Finset.univ A ((4 * k + 1 : ℕ) : ℝ) ↔ PWWindow g A) :=
  C_eligibility

end ProtectiveWithdrawal.Cards
