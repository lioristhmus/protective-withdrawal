module

public import ProtectiveWithdrawal.Cards.Definitions.D_eligibility_v1
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Each holder gives exactly k+1 workers. On any bounded path, the
numbers of shifts and allowances of each reader on every interval have
uniform errors about their respective shares (k+1)/n and 1/n. -/
def T_frequency : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∀ u : PWReader k, (∑ i, if PWDist u i % 2 = 1 then 0 else 1) = k + 1) ∧
    ∀ (e : ℕ → PWReader k) (X : ℕ → PWReader k → ℕ) (B : ℝ),
      PWBoundedLoads e X B →
      ∀ (s t : ℕ) (i : PWReader k),
        let n : ℝ := (2 * k + 1 : ℕ)
        let w : ℝ := (k + 1 : ℕ)
        let W : ℕ := ∑ j ∈ Finset.range t, if PWDist (e (s + j)) i % 2 = 1 then 0 else 1
        let N : ℕ := ∑ j ∈ Finset.range t, if e (s + j) = i then 1 else 0
        n * W ≤ w * t + B ∧ w * t ≤ n * W + (n - 1) * B ∧
        n * N ≤ t + 2 * B ∧ (t : ℝ) ≤ n * N + 2 * (n - 1) * B

end ProtectiveWithdrawal.Cards
