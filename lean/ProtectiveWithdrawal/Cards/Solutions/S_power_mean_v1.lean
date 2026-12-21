module

public import ProtectiveWithdrawal.Cards.Theorems.T_power_mean
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Factor each weighted sum and recover the mean of the p-th powers.
The mass identity uses power addition with nonzero total exponent even
at zero. Cancel inverse powers in the cost identity only at a positive
parent, using the single-child bound to handle a zero parent. -/
theorem S_power_mean_v1 : T_power_mean := by
  unfold T_power_mean
  intro a ha p hp F w f hf hu
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hr : 0 ≤ 1 / p := (one_div_pos.mpr hp').le
  have havg : 0 ≤ (∑ i, (f i) ^ p) / (a : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) p) ha'.le
  have hF : 0 ≤ F f := Real.rpow_nonneg havg _
  have hpow : (F f) ^ p = (∑ i, (f i) ^ p) / (a : ℝ) := by
    unfold F
    rw [one_div, Real.rpow_inv_rpow havg hp'.ne']
  have lower (i : Fin a) : f i * (a : ℝ) ^ (-(1 / p)) ≤ F f := by
    have hi : (f i) ^ p ≤ ∑ j, (f j) ^ p :=
      Finset.single_le_sum (f := fun j => (f j) ^ p)
        (fun j _ => Real.rpow_nonneg (hf j) p) (Finset.mem_univ i)
    calc
      _ = ((f i) ^ p / (a : ℝ)) ^ (1 / p) := by
        rw [Real.div_rpow (Real.rpow_nonneg (hf i) p) ha'.le,
          Real.rpow_neg ha'.le, one_div, Real.rpow_rpow_inv (hf i) hp'.ne', div_eq_mul_inv]
      _ ≤ F f := Real.rpow_le_rpow
        (div_nonneg (Real.rpow_nonneg (hf i) p) ha'.le)
        (div_le_div_of_nonneg_right hi ha'.le) hr
  have weighted (c : Fin a → ℝ) :
      (∑ i, w f i * c i) =
        (F f) ^ (1 - p) * ((∑ i, (f i) ^ (p - 1) * c i) / (a : ℝ)) := by
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold w
    rw [div_mul_eq_mul_div, mul_assoc]
  refine ⟨hF, ?_, ?_, ?_, lower, ?_, ?_⟩
  · apply Real.rpow_le_one havg _ hr
    apply (div_le_one ha').mpr
    calc
      _ ≤ ∑ _i : Fin a, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Real.rpow_le_one (hf i) (hu i) hp'.le
      _ = (a : ℝ) := by simp
  · intro i
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hF _)
      (Real.rpow_nonneg (hf i) _)) ha'.le
  · have heq : (∑ i, (f i) ^ (p - 1) * f i) = ∑ i, (f i) ^ p := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Real.rpow_add_one' (hf i) (show p - 1 + 1 ≠ 0 by
        rw [sub_add_cancel]
        exact hp'.ne'), sub_add_cancel]
    rw [weighted, heq, ← hpow, ← Real.rpow_add' hF (show 1 - p + p ≠ 0 by
      rw [sub_add_cancel]
      exact one_ne_zero), sub_add_cancel, Real.rpow_one]
  · intro g hg hgf
    exact Real.rpow_le_rpow
      (div_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hg i) p) ha'.le)
      (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (hg i) (hgf i) hp'.le) ha'.le) hr
  · intro c hc
    rw [Finset.sum_sub_distrib, sub_div]
    apply congrArg₂ (· - ·)
    · rw [hpow, ← Finset.sum_div, div_right_comm]
    · rcases hF.eq_or_lt with hz | hpos
      · have hcz (i : Fin a) : c i = 0 := by
          apply hc i
          exact le_antisymm (le_of_not_gt fun hi =>
            (mul_pos hi (Real.rpow_pos_of_pos ha' (-(1 / p)))).not_ge
              ((lower i).trans hz.ge)) (hf i)
        simp [hcz]
      · rw [weighted, ← mul_assoc, ← Real.rpow_add hpos, sub_add_sub_cancel,
          sub_self, Real.rpow_zero, one_mul]

end ProtectiveWithdrawal.Cards
