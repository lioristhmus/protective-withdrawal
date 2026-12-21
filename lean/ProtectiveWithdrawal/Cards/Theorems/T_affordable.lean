module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.2. With all outside readers retained, restoring feasibility
at some finite capacity requires at least r+1 additional names. At equality
feasibility is equivalent to odd cyclic gaps. The number of such minimum
choices is positive and given by the indicated coefficient. -/
def T_affordable : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 →
    2 * k + 1 = r * (2 * a + 1) →
    let good := fun S : Finset (PWReader k) =>
      ∃ B, PWFeasible (2 * a + 1) Finset.univ (PWAuth S) B
    let count := Nat.card {S : Finset (PWReader k) //
      PWOutside k a ⊆ S ∧ (S \ PWOutside k a).card = r + 1 ∧ good S}
    (∀ S, PWOutside k a ⊆ S →
      (good S → r + 1 ≤ (S \ PWOutside k a).card) ∧
      ((S \ PWOutside k a).card = r + 1 → (good S ↔ PWOddGaps S))) ∧
    0 < count ∧
    count = ((∑ t ∈ Finset.range (a + 1),
      Polynomial.C (Nat.choose (a + t) (2 * t)) * Polynomial.X ^ t : Polynomial ℕ) ^ r).coeff
        ((r + 1) / 2)

end ProtectiveWithdrawal.Cards
