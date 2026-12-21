module

public import ProtectiveWithdrawal.Cards.Definitions.D_eligibility_v1
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Theorem 3.1. For any set of requesters, a finite capacity exists
exactly under the count condition on that set. In that case a minimum
exists and is at most 4k(k+1). When all readers may ask, every minimum
is at least 4k+1, with 4k+1 attained as the minimum exactly under the
window condition. -/
def T_eligibility : Prop :=
  ∀ (k g : ℕ) (A : PWReader k → Finset (PWReader k)),
    1 ≤ k → 3 ≤ g → PWAllowable A →
    (∀ R : Finset (PWReader k),
      ((∃ B : ℝ, PWFeasible g R A B) ↔ ∀ i ∈ R, 2 * k + 1 ≤ g * (A i).card) ∧
      ((∃ B : ℝ, PWFeasible g R A B) →
        ∃ B : ℝ, PWMinimum g R A B ∧ B ≤ ((4 * k * (k + 1) : ℕ) : ℝ))) ∧
    (∀ B : ℝ, PWMinimum g Finset.univ A B → ((4 * k + 1 : ℕ) : ℝ) ≤ B) ∧
    (PWMinimum g Finset.univ A ((4 * k + 1 : ℕ) : ℝ) ↔ PWWindow g A)

end ProtectiveWithdrawal.Cards
