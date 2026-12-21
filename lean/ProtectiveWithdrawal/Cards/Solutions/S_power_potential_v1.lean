module

public import ProtectiveWithdrawal.Cards.Theorems.T_power_potential
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Divide the potential increment by the positive factor x^(r-1).
For t = y/x, Bernoulli's inequality compares the two increments from
the node values, and t ≤ 1 compares the coefficients of the old cost. -/
theorem S_power_potential_v1 : T_power_potential := by
  unfold T_power_potential
  intro p q x y c d hp hpq hy hyx hd hd0 hc0 hq
  by_cases hx0 : x = 0
  · have hy0 := le_antisymm (hyx.trans hx0.le) hy
    rw [hd0 hy0, hc0 hx0, hy0, hx0]
  have hx := lt_of_le_of_ne (hy.trans hyx) (Ne.symm hx0)
  let t := y / x
  have ht : 0 ≤ t := div_nonneg hy hx.le
  have ht1 : t ≤ 1 := (div_le_one hx).2 hyx
  have normalize (r : ℝ) :
      y ^ r / r - y ^ (r - 1) * d ≤ x ^ r / r - x ^ (r - 1) * c ↔
      c ≤ x * ((1 - t ^ r) / r) + t ^ (r - 1) * d := by
    have hxr : x ^ r = x ^ (r - 1) * x := by
      rw [← Real.rpow_add_one hx0, sub_add_cancel]
    have inc : x ^ r / r - x ^ (r - 1) * c - (y ^ r / r - y ^ (r - 1) * d) =
        x ^ (r - 1) * (x * ((1 - t ^ r) / r) + t ^ (r - 1) * d - c) := by
      rw [show y = t * x from (div_mul_cancel₀ y hx0).symm,
        Real.mul_rpow ht hx.le, Real.mul_rpow ht hx.le, hxr]
      ring
    rw [← sub_nonneg, inc, mul_nonneg_iff_of_pos_left (Real.rpow_pos_of_pos hx _), sub_nonneg]
  have hp0 := zero_lt_one.trans_le hp
  have hq0 := hp0.trans_le hpq
  have value : (1 - t ^ q) / q ≤ (1 - t ^ p) / p := by
    have hs : -1 ≤ t ^ p - 1 := by linarith only [Real.rpow_nonneg ht p]
    have hb := one_add_mul_self_le_rpow_one_add hs ((one_le_div hp0).2 hpq)
    rw [show 1 + (t ^ p - 1) = t ^ p by ring, ← Real.rpow_mul ht, mul_div_cancel₀ q hp0.ne'] at hb
    apply (div_le_iff₀ hq0).2
    rw [show (1 - t ^ p) / p * q = -(q / p * (t ^ p - 1)) by ring]
    linarith only [hb]
  have cost : t ^ (q - 1) ≤ t ^ (p - 1) :=
    Real.rpow_le_rpow_of_exponent_ge' ht ht1 (sub_nonneg.mpr hp) (sub_le_sub_right hpq 1)
  apply (normalize p).mpr
  exact ((normalize q).mp hq).trans (add_le_add (mul_le_mul_of_nonneg_left value hx.le)
    (mul_le_mul_of_nonneg_right cost hd))

end ProtectiveWithdrawal.Cards
