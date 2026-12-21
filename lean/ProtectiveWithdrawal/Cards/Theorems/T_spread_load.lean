module

public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- For any sequence of allowance holders on an odd cycle, if the prefix
counts differ pairwise by at most two, then the reflected loads starting
at zero are bounded by 4k(k+1). Reader i rests precisely at odd clockwise
distances from the holder. -/
def T_spread_load : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ (holder : ℕ → Fin (2 * k + 1)) (N : ℕ → Fin (2 * k + 1) → ℕ),
    let dist (e i : Fin (2 * k + 1)) :=
      if e.val ≤ i.val then i.val - e.val else i.val + (2 * k + 1) - e.val
    (∀ e, N 0 e = 0) →
    (∀ t e, N (t + 1) e = N t e + (if holder t = e then 1 else 0)) →
    (∀ t e f, N t e ≤ N t f + 2) →
    ∃ X : ℕ → Fin (2 * k + 1) → ℕ,
      (∀ i, X 0 i = 0) ∧
      (∀ t i, X (t + 1) i = X t i + k -
        (if dist (holder t) i % 2 = 1 then 2 * k + 1 else 0)) ∧
      (∀ t i, X t i ≤ 4 * k * (k + 1))

end ProtectiveWithdrawal.Cards
