module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- In a single block of length 2a+1, keep the last name. Odd cyclic
gaps force an even number of additional names. The number of ways to
insert 2t names is the indicated binomial coefficient, also for t > a. -/
def T_single_gaps : Prop :=
  ∀ a : ℕ, 2 ≤ a →
    (∀ T : Finset (PWReader a), PWAt a (2 * a) ∈ T → PWOddGaps T → T.card % 2 = 1) ∧
    ∀ t : ℕ, Nat.card {T : Finset (PWReader a) //
      PWAt a (2 * a) ∈ T ∧ PWOddGaps T ∧ T.card = 2 * t + 1} =
        Nat.choose (a + t) (2 * t)

end ProtectiveWithdrawal.Cards
