module

public import ProtectiveWithdrawal.Cards.Theorems.T_work
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProtectiveWithdrawal.Cards

open scoped ENNReal

/-- Exchange the two nonnegative sums over child and parent, then use
the conditional means. The real geometric series gives a finite sum
before any conversion of the total back to real hours. -/
theorem S_work_v1 : T_work := by
  unfold T_work
  intro initial total later
  constructor
  · intro q h μ hh hμ hlt p x c _hp start rows cost cols hours
    have counts (j : ℕ) : (∑' i, p j i) = ENNReal.ofReal ((q : ℝ) * μ ^ j) := by
      induction j with
      | zero =>
        rw [pow_zero, mul_one, ENNReal.ofReal_natCast]
        calc
          (∑' i, p 0 i) = ∑ i ∈ Finset.range q, p 0 i := by
            apply tsum_eq_sum
            intro i hi
            rw [start, ite_eq_right (mt Finset.mem_range.mpr hi)]
          _ = ∑ _i ∈ Finset.range q, (1 : ℝ≥0∞) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [start, ite_eq_left (Finset.mem_range.mp hi)]
          _ = q := by rw [Finset.sum_const, nsmul_one, Finset.card_range]
      | succ j ih =>
        calc
          (∑' l, p (j + 1) l) = ∑' l, ∑' i, c j i l := tsum_congr (cols j)
          _ = ∑' i, ∑' l, c j i l := ENNReal.tsum_comm
          _ = ∑' i, p j i * ENNReal.ofReal μ := tsum_congr (rows j)
          _ = ENNReal.ofReal ((q : ℝ) * μ ^ (j + 1)) := by
            rw [ENNReal.tsum_mul_right, ih, ← ENNReal.ofReal_mul' hμ, pow_succ, mul_assoc]
    have byGen (j : ℕ) : hours j = ENNReal.ofReal (initial q h * μ ^ j) := by
      calc
        hours j = ∑' i, p j i * ENNReal.ofReal h := tsum_congr (cost j)
        _ = ENNReal.ofReal (initial q h * μ ^ j) := by
          rw [ENNReal.tsum_mul_right, counts, ← ENNReal.ofReal_mul' hh, mul_right_comm]
    have hi : 0 ≤ initial q h := mul_nonneg (Nat.cast_nonneg q) hh
    have h0 : (hours 0).toReal = initial q h := by
      rw [byGen, pow_zero, mul_one, ENNReal.toReal_ofReal hi]
    have geom := hasSum_geometric_of_lt_one hμ hlt
    have hsum : (∑' j, hours j) = ENNReal.ofReal (total q h μ) := by
      have hs := geom.mul_left (initial q h)
      calc
        (∑' j, hours j) = ∑' j : ℕ, ENNReal.ofReal (initial q h * μ ^ j) :=
          tsum_congr byGen
        _ = ENNReal.ofReal (total q h μ) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hi (pow_nonneg hμ j))
            hs.summable, hs.tsum_eq, ← div_eq_mul_inv]
    have finite : (∑' j, hours j) ≠ ∞ := by rw [hsum]; exact ENNReal.ofReal_ne_top
    have realTotal : (∑' j, hours j).toReal = total q h μ := by
      rw [hsum, ENNReal.toReal_ofReal (div_nonneg hi (sub_nonneg.mpr hlt.le))]
    refine ⟨counts, h0, finite, ?_, realTotal, ?_⟩
    · rw [realTotal, geom.tsum_eq, ← div_eq_mul_inv]
    · have split : (∑' j, hours j) = hours 0 + ∑' j, hours (j + 1) :=
        tsum_eq_zero_add' ENNReal.summable
      rw [split, ENNReal.add_ne_top] at finite
      rw [split, ENNReal.toReal_add finite.1 finite.2, h0] at realTotal
      exact eq_sub_of_add_eq' realTotal
  · norm_num [later, total, initial]

end ProtectiveWithdrawal.Cards
