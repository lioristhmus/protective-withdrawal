module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace ProtectiveWithdrawal.Cards

open scoped ENNReal

/-- Expected hours in §6. In generation j, p j i is the probability that
review i arises, x j i its unconditional expected hours, and c j i l the
probability that i is the assigned parent of review l in generation j+1.
The row and hour identities encode the conditional means without division.
The column identity counts each child once. Sum these contributions over
all labels and generations, and compare the two hypothetical workloads. -/
def T_work : Prop :=
  let initial (q : ℕ) (h : ℝ) := (q : ℝ) * h
  let total (q : ℕ) (h μ : ℝ) := initial q h / (1 - μ)
  let later (q : ℕ) (h μ : ℝ) := total q h μ - initial q h
  (∀ (q : ℕ) (h μ : ℝ), 0 ≤ h → 0 ≤ μ → μ < 1 →
    ∀ (p x : ℕ → ℕ → ℝ≥0∞) (c : ℕ → ℕ → ℕ → ℝ≥0∞),
      (∀ j i, p j i ≤ 1) →
      (∀ i, p 0 i = if i < q then 1 else 0) →
      (∀ j i, (∑' l, c j i l) = p j i * ENNReal.ofReal μ) →
      (∀ j i, x j i = p j i * ENNReal.ofReal h) →
      (∀ j l, p (j + 1) l = ∑' i, c j i l) →
      let hours (j : ℕ) := ∑' i, x j i
      (∀ j, (∑' i, p j i) = ENNReal.ofReal ((q : ℝ) * μ ^ j)) ∧
      (hours 0).toReal = initial q h ∧
      (∑' j, hours j) ≠ ∞ ∧
      (∑' j, hours j).toReal = initial q h * ∑' j : ℕ, μ ^ j ∧
      (∑' j, hours j).toReal = total q h μ ∧
      (∑' j, hours (j + 1)).toReal = later q h μ) ∧
  (initial 30 2 = 60 ∧ initial (2 * 30) (2 / 2) = 60 ∧
    total 30 2 (1 / 4) = 80 ∧ total (2 * 30) (2 / 2) (1 / 2) = 120 ∧
    total 30 2 (1 / 4) < 100 ∧ 100 < total (2 * 30) (2 / 2) (1 / 2) ∧
    later 30 2 (1 / 4) = 20 ∧ later (2 * 30) (2 / 2) (1 / 2) = 60 ∧
    15 ≤ total 30 2 (1 / 4) ∧ (10 : ℝ) < 15)

end ProtectiveWithdrawal.Cards
