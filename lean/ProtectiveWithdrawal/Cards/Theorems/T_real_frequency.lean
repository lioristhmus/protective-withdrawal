module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- On any interval of T rounds, a nonnegative starting load and an
endpoint bound B suffice for the break and edge estimates at real recovery R.
When reader 1 is served every fifth round, the holder count at 9 also
satisfies the lower estimate, with the boundary error given by the phase. -/
def T_real_frequency : Prop :=
  ∀ (R B : ℝ) (e : ℕ → PWReader 7) (X : ℕ → PWReader 7 → ℝ) (T : ℕ),
    (∀ i, 0 ≤ X 0 i) →
    (∀ t < T, ∀ i, X (t + 1) i =
      if PWDist (e t) i % 2 = 1 then max 0 (X t i - R) else X t i + 7) →
    (∀ i, X T i ≤ B) →
    let b (i : PWReader 7) : ℕ := ∑ t ∈ Finset.range T, if PWDist (e t) i % 2 = 1 then 1 else 0
    let N : ℕ := ∑ t ∈ Finset.range T, if e t = 9 then 1 else 0
    (∀ i, 7 * (T : ℝ) ≤ (7 + R) * b i + B) ∧
    N + b 8 + b 9 = T ∧ (7 + R) * N ≤ (R - 7) * T + 2 * B ∧
    ∀ s : ℕ, (∀ t < T, (s + t) % 5 = 0 → e t ∈ PWAuth (PWOutside 7 2) 1) →
      T + (s + 4) % 5 ≤ 5 * N + (s + T + 4) % 5

end ProtectiveWithdrawal.Cards
