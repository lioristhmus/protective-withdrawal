module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- The discount product in Appendix C.1 admits exactly the deadlines at
or above the stated ceiling. Its scaled threshold differs from half the
logarithm of the department count by at most a constant depending only on δ. -/
def T_whole_log : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    let lambda0 := Real.log (1 / δ)
    0 < lambda0 ∧
    ∃ C : ℝ, ∀ a : ℕ, 2 ≤ a →
      let N := ⌈(∑ s ∈ Finset.Icc 2 a, -Real.log (1 - 1 / (2 * (s : ℝ)))) / lambda0⌉₊
      (∀ H : ℕ, δ ^ H ≤ (∏ s ∈ Finset.Icc 2 a, (1 - 1 / (2 * (s : ℝ)))) ↔ N ≤ H) ∧
      |lambda0 * (N : ℝ) - (1 / 2) * Real.log a| ≤ C

end ProtectiveWithdrawal.Cards
