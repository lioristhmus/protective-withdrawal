module

public import ProtectiveWithdrawal.Cards.Theorems.T_disc_mass
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- Use a point mass when the endpoint discounts coincide.
private lemma endpointWeights {d x : ℝ} (lo : d ≤ x) (hi : x ≤ 1) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧ u + v * d = x := by
  rcases (lo.trans hi).lt_or_eq with hd | hd
  · let v := (1 - x) / (1 - d)
    have hp := sub_pos.mpr hd
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hi) hp.le
    have hv' : v ≤ 1 := (div_le_one₀ hp).mpr (sub_le_sub_left lo 1)
    refine ⟨1 - v, v, sub_nonneg.mpr hv', hv, sub_add_cancel _ _, ?_⟩
    calc
      1 - v + v * d = 1 - v * (1 - d) := by
        rw [mul_sub, mul_one, sub_sub_eq_add_sub, sub_add_eq_add_sub]
      _ = 1 - (1 - x) := by rw [show v * (1 - d) = 1 - x from div_mul_cancel₀ _ hp.ne']
      _ = x := sub_sub_cancel _ _
  · have hx : x = 1 := le_antisymm hi (hd ▸ lo)
    exact ⟨1, 0, zero_le_one, le_rfl, add_zero _, by rw [zero_mul, add_zero, hx]⟩

-- Adding the two point masses also works when H is zero.
private lemma dateLottery {H : ℕ} {δ x : ℝ} (lo : δ ^ H ≤ x) (hi : x ≤ 1) :
    ∃ w : Fin (H + 1) → ℝ, (∀ t, 0 ≤ w t) ∧
      (∑ t, w t) = 1 ∧ (∑ t, w t * δ ^ t.val) = x := by
  obtain ⟨u, v, hu, hv, hsum, hmean⟩ := endpointWeights lo hi
  refine ⟨fun t => (if t = 0 then u else 0) + (if t = Fin.last H then v else 0), ?_, ?_, ?_⟩
  · intro t
    apply add_nonneg
    · split
      · exact hu
      · exact le_rfl
    · split
      · exact hv
      · exact le_rfl
  · simpa [Finset.sum_add_distrib] using hsum
  · simpa [add_mul, ite_mul, Finset.sum_add_distrib] using hmean

/-- Bound the discount on each draw. Conversely, draw the list with the
normalized weights and draw the date independently with the required mean. -/
theorem S_disc_mass_v1 : T_disc_mass := by
  intro k a H m δ hδ hδ' A hA
  constructor
  · intro p hp
    obtain ⟨hpos, hsum, hlist⟩ := hp.1 hA
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S
      exact Finset.sum_nonneg fun t _ => mul_nonneg (hpos S t) (pow_nonneg hδ.le _)
    · intro S h
      by_contra hn
      apply h.ne'
      apply Finset.sum_eq_zero
      intro t _
      have e : p S t = 0 := le_antisymm (le_of_not_gt fun h => hn (hlist S t h)) (hpos S t)
      rw [e, zero_mul]
    · calc
        δ ^ H = (∑ S, ∑ t, p S t) * δ ^ H := by rw [hsum, one_mul]
        _ = ∑ S, ∑ t, p S t * δ ^ H := by simp only [Finset.sum_mul]
        _ ≤ ∑ S, PWDiscounted δ p S := by
          apply Finset.sum_le_sum
          intro S _
          apply Finset.sum_le_sum
          intro t _
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hδ.le hδ'.le (Nat.le_of_lt_succ t.isLt)) (hpos S t)
    · rw [← hsum]
      apply Finset.sum_le_sum
      intro S _
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_of_le_one_right (hpos S t) (pow_le_one₀ hδ.le hδ'.le)
  · intro q hpos hlist lo hi
    let x := ∑ S, q S
    have hx : 0 < x := lt_of_lt_of_le (pow_pos hδ H) lo
    obtain ⟨w, hw, hsum, hmean⟩ := dateLottery lo hi
    refine ⟨fun S t => q S / x * w t, ⟨fun _ => ⟨?_, ?_, ?_⟩, fun hn => (hn hA).elim⟩, ?_⟩
    · exact fun S t => mul_nonneg (div_nonneg (hpos S) hx.le) (hw t)
    · simp only [← Finset.mul_sum, hsum, mul_one, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hx.ne'
    · intro S t h
      apply hlist
      by_contra hn
      have e : q S = 0 := le_antisymm (le_of_not_gt hn) (hpos S)
      change 0 < q S / x * w t at h
      rw [e, zero_div, zero_mul] at h
      exact lt_irrefl _ h
    · funext S
      change (∑ t, q S / x * w t * δ ^ t.val) = q S
      simp only [mul_assoc, ← Finset.mul_sum, hmean]
      exact div_mul_cancel₀ _ hx.ne'

end ProtectiveWithdrawal.Cards
