module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendices B.2 and B.4. The personal queue starts empty, uses every
available slot before taking the day's arrivals, and has at most one
slot per day. Its size is at most one plus any uniform bound on interval
excess. Daily balance and block alternation give size at most 4m+n.
For the five-reader parameters, if no return precedes a double in its
block, the size is at most seven. -/
def T_queue_sizes : Prop :=
  ∀ A S q : ℕ → ℕ, q 0 = 0 →
    (∀ t, q (t + 1) = q t - S t + A t) → (∀ t, S t ≤ 1) →
    (∀ C : ℕ, (∀ a b, a ≤ b →
      (∑ t ∈ Finset.Ico a b, A t) ≤ (∑ t ∈ Finset.Ico a b, S t) + C) →
      ∀ t, q t ≤ C + 1) ∧
    (∀ T m n : ℕ, 0 < T → 1 ≤ n → ∀ R z : ℕ → ℕ,
      let G := fun (f : ℕ → ℕ) j => ∑ u ∈ Finset.range T, f (j * T + u)
      (∀ t, A t + R t ≤ S t + 2 * z t) →
      (∀ j, G z j ≤ m) →
      (∀ a b, a ≤ b →
        2 * (∑ j ∈ Finset.Ico a b, G z (j + 1)) ≤
          (∑ j ∈ Finset.Ico a b, G R j) + (n - 1)) →
      (∀ t, q t ≤ 4 * m + n) ∧
      (T = 10 → m = 1 → n = 5 →
        (∀ j u, u < T → 0 < z (j * T + u) → ∀ v < u, R (j * T + v) = 0) →
        ∀ t, q t ≤ 7))

end ProtectiveWithdrawal.Cards
