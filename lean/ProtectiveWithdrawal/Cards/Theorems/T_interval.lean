module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Starting from zero, each round adds k and a break then removes up to n.
At time T the load is the largest net increment on a suffix of [0,T).
The two clauses express an upper bound and attainment without signed subtraction. -/
def T_interval : Prop :=
  ∀ (k n : ℕ) (rest : ℕ → Bool) (X : ℕ → ℕ),
    X 0 = 0 →
    (∀ t, X (t + 1) = X t + k - (if rest t then n else 0)) →
    let breaks (s T : ℕ) := ∑ j ∈ Finset.range (T - s), if rest (s + j) then 1 else 0
    ∀ T : ℕ, (∀ s ≤ T, k * (T - s) ≤ X T + n * breaks s T) ∧
      ∃ s ≤ T, k * (T - s) = X T + n * breaks s T

end ProtectiveWithdrawal.Cards
