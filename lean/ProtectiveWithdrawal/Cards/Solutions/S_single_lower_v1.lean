module

public import ProtectiveWithdrawal.Cards.Theorems.T_single_lower
public import ProtectiveWithdrawal.Cards.Theorems.T_erasure
public import ProtectiveWithdrawal.Cards.Theorems.T_band_log
public import ProtectiveWithdrawal.Cards.Theorems.T_group_trace
import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Bound the contribution of the first group on a common exponential
scale. The two units lost in its size allow for rounding and one survivor. -/
private lemma first_log {m : ℕ} {v K a E t η : ℝ}
    (hv : 1 < v) (hm : 1 ≤ m) (hsize : a / K ≤ (m : ℝ) + 1)
    (ht : t ≤ (1 / K / v) * a + E) (hη : 0 ≤ η) (he : η ≤ Real.exp (-t)) :
    Real.log ((1 - 1 / v) ^ (m - 1) + v ^ 2 * η) ≤
      Real.log (Real.exp (2 / v + E) + v ^ 2) - t := by
  have hv0 := zero_lt_one.trans hv
  have hp : 0 < 1 - 1 / v := sub_pos.mpr ((div_lt_one₀ hv0).mpr hv)
  have hdecay : (1 - 1 / v) ^ (m - 1) ≤ Real.exp (2 / v + E) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.log_le_iff_le_exp (pow_pos hp _), Real.log_pow,
      Nat.cast_sub hm, Nat.cast_one]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp)
      (sub_nonneg.mpr hm')
    have h2 := mul_le_mul_of_nonneg_right hsize (inv_pos.mpr hv0).le
    simp only [div_eq_mul_inv] at h1 h2 ht ⊢
    linarith only [h1, h2, ht]
  have hsum := add_le_add hdecay (mul_le_mul_of_nonneg_left he (sq_nonneg v))
  rw [← add_mul] at hsum
  have hl := Real.log_le_log
    (add_pos_of_pos_of_nonneg (pow_pos hp _) (mul_nonneg (sq_nonneg v) hη)) hsum
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hl
  exact hl

/-- Take logarithms of the combined estimate, retaining all K−1 other
groups and allowing an arbitrary offset E in the decay scale. -/
private lemma combined_log {v K a H : ℕ} {E t δ η : ℝ}
    (hv : 1 < (v : ℝ)) (hK : 2 ≤ K) (ha : K ≤ a) (hδ : 0 < δ)
    (ht : t ≤ (1 / (K : ℝ) / v) * a + E) (hη : 0 ≤ η) (he : η ≤ Real.exp (-t))
    (bound : (δ ^ H) ^ v ≤ ((1 - 1 / (v : ℝ)) ^ (a / K - 1) + (v : ℝ) ^ 2 * η) ^ v *
      (2 / (((a / K : ℕ) : ℝ) + 1)) ^ (K - 1)) :
    ((K : ℝ) - 1) / v * Real.log a + t -
      (((K : ℝ) - 1) / v * Real.log (2 * (K : ℝ)) +
        Real.log (Real.exp (2 / (v : ℝ) + E) + (v : ℝ) ^ 2)) ≤
      Real.log (1 / δ) * H := by
  let m := a / K
  have hk : 0 < K := by omega
  have hk' : (0 : ℝ) < K := by exact_mod_cast hk
  have hkm : 0 ≤ (K : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ K by omega))
  have hv0 := zero_lt_one.trans hv
  have hm : 1 ≤ m := Nat.div_pos ha hk
  have hm0 : 0 < (m : ℝ) + 1 := by positivity
  have hrem : a < (m + 1) * K := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self m)
  have hsize : (a : ℝ) ≤ ((m : ℝ) + 1) * K := by exact_mod_cast hrem.le
  have h1 := first_log hv hm ((div_le_iff₀ hk').mpr hsize) ht hη he
  have h2 := Real.log_le_log (by exact_mod_cast hk.trans_le ha : (0 : ℝ) < a) hsize
  rw [Real.log_mul hm0.ne' hk'.ne'] at h2
  have hp : 0 < 1 - 1 / (v : ℝ) := sub_pos.mpr ((div_lt_one₀ hv0).mpr hv)
  have hb := Real.log_le_log (pow_pos (pow_pos hδ H) v) bound
  rw [Real.log_mul (pow_pos (add_pos_of_pos_of_nonneg (pow_pos hp _)
      (mul_nonneg (sq_nonneg _) hη)) _).ne' (pow_pos (div_pos zero_lt_two hm0) _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
    Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one, Real.log_div two_ne_zero hm0.ne'] at hb
  rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hk'.ne']
  apply (mul_le_mul_iff_right₀ hv0).mp
  rw [mul_sub, mul_add (v : ℝ), mul_add (v : ℝ), ← mul_assoc _ (_ / _) _, mul_div_cancel₀ _ hv0.ne',
    ← mul_assoc _ (_ / _) _, mul_div_cancel₀ _ hv0.ne']
  linarith only [hb, mul_le_mul_of_nonneg_left h1 hv0.le,
    mul_le_mul_of_nonneg_left h2 hkm]

private lemma cutoff_bounds {θ η : ℝ} {a : ℕ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    0 ≤ PWTraceCutoff a η ∧ θ * PWTraceCutoff a η ≤ θ * a + 0 ∧
      η ≤ Real.exp (-(θ * PWTraceCutoff a η)) := by
  unfold PWTraceCutoff
  split
  next e =>
    rw [e, add_zero]
    exact ⟨Nat.cast_nonneg _, le_rfl, (Real.exp_pos _).le⟩
  next e =>
    have p := hη.lt_of_ne (Ne.symm e)
    have hL := le_min (Nat.cast_nonneg a) (Real.log_nonneg ((one_le_div p).mpr hη1))
    refine ⟨hL, ?_, ?_⟩
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hθ.le
    · have h := (mul_le_of_le_one_left hL hθ1).trans (min_le_right _ _)
      rw [one_div, Real.log_inv] at h ⊢
      exact (Real.log_le_iff_le_exp p).mp (by linarith only [h])

private lemma power_scale {θ γ a : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (ha : 0 < a) :
    γ * Real.log a ≤ θ * a + -(γ * Real.log (θ / γ)) := by
  have hp := div_pos hθ hγ
  have h := mul_le_mul_of_nonneg_left (Real.log_le_self (mul_pos hp ha).le) hγ.le
  rw [Real.log_mul hp.ne' ha.ne', ← mul_assoc γ (θ / γ), mul_div_cancel₀ _ hγ.ne'] at h
  linarith only [h]

/-- The same equal groups work at all tolerances. Use the cutoff for
the uniform estimate and the tangent bound on log for power tolerances. -/
theorem S_single_lower_v1 (attain : T_erasure) (band : T_band_log)
    (groups : T_group_trace) : T_single_lower := by
  unfold T_single_lower
  intro r hr ho δ hd hd1 v K lambda0 single
  have hk : 2 ≤ PWWidth r := by unfold PWWidth; omega
  have hk' : 2 ≤ K := by unfold K; exact_mod_cast hk
  have hv : 1 < v := by unfold v; exact_mod_cast (show 1 < 4 * r by omega)
  have hv0 := zero_lt_one.trans hv
  have hk0 : 0 < K := by linarith only [hk']
  have hp : 0 < lambda0 := Real.log_pos ((one_lt_div hd).mpr hd1)
  let θ := 1 / K / v
  let d := (K - 1) / v
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ1 : θ ≤ 1 := by
    unfold θ
    apply (div_le_one₀ hv0).mpr
    exact ((div_le_one₀ hk0).mpr (by linarith only [hk'])).trans hv.le
  have hd0 : 0 < d := div_pos (by linarith only [hk']) hv0
  have ok (a : ℕ) (ha : PWWidth r ≤ a) (η : ℝ) (hη : 0 ≤ η) :
      PWTraceOK (PWSize a r) a r PWOfferMode.single δ η (single a η) :=
    ((attain r hr ho δ hd hd1).1 a (hk.trans ha) η hη).2.1
  constructor
  · intro a ha η hη
    obtain ⟨μ, valid, _⟩ := ok a ha η hη
    have size : 1 ≤ PWSize a r ∧ 2 * PWSize a r + 1 = r * (2 * a + 1) := by
      unfold PWSize
      rw [show r * (2 * a + 1) = 2 * (r * a) + r by ring]
      omega
    exact band _ a r size.1 (hk.trans ha) hr ho size.2 ha δ hd hd1 true true _ ⟨μ, valid⟩
  have lower (E : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℕ, PWWidth r ≤ a →
      ∀ t η : ℝ, t ≤ θ * a + E → 0 ≤ η → η ≤ Real.exp (-t) → ∀ H : ℕ,
      PWTraceOK (PWSize a r) a r PWOfferMode.single δ η H →
        d * Real.log a + t - C ≤ lambda0 * H := by
    let B := d * Real.log (2 * K) + Real.log (Real.exp (2 / v + E) + v ^ 2)
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    intro a ha t η ht hη he H ok
    have size : 1 ≤ PWSize a r ∧ 2 * PWSize a r + 1 = r * (2 * a + 1) := by
      unfold PWSize
      rw [show r * (2 * a + 1) = 2 * (r * a) + r by ring]
      omega
    have bound := groups _ a r size.1 (hk.trans ha) hr ho size.2 ha δ η hd hd1 hη true H ok
    have eqv : ((4 * r : ℕ) : ℝ) = v := by unfold v; rw [Nat.cast_mul, Nat.cast_ofNat]
    have hv' : 1 < ((4 * r : ℕ) : ℝ) := eqv.symm ▸ hv
    have ht' : t ≤ (1 / (PWWidth r : ℝ) / ((4 * r : ℕ) : ℝ)) * a + E := by
      rw [eqv]
      exact ht
    have hb := combined_log hv' hk ha hd ht' hη he bound
    rw [eqv] at hb
    exact (sub_le_sub_left (le_max_left B 0) _).trans hb
  constructor
  · obtain ⟨C, _, hC⟩ := lower 0
    let b := min d θ
    have hb : 0 < b := lt_min hd0 hθ
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * C / b))
    refine ⟨b / (2 * lambda0), by positivity, max (PWWidth r) N,
      hk.trans (le_max_left _ _), ?_⟩
    intro a ha η hη hη1
    obtain ⟨hwa, hna⟩ := max_le_iff.mp ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have ha0 := zero_lt_one.trans_le ha1
    have hlarge := (Real.le_log_iff_exp_le ha0).mpr (hN.le.trans (Nat.cast_le.mpr hna))
    have hcost := (div_le_iff₀ hb).mp hlarge
    obtain ⟨hn, ht, he⟩ := cutoff_bounds (a := a) hθ hθ1 hη hη1
    have h := hC a hwa _ η ht hη he _ (ok a hwa η hη)
    have hlog := mul_le_mul_of_nonneg_right (show b ≤ d from min_le_left _ _)
      (Real.log_nonneg ha1)
    have hc := mul_le_mul_of_nonneg_right (show b ≤ θ from min_le_right _ _) hn
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * lambda0)]
    linarith only [hcost, h, hlog, hc, mul_nonneg hb.le hn]
  · intro γ hγ
    obtain ⟨C, hC, h⟩ := lower (-(γ * Real.log (θ / γ)))
    refine ⟨C, hC, ?_⟩
    intro a ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have he : (a : ℝ) ^ (-γ) ≤ Real.exp (-(γ * Real.log a)) := by
      rw [Real.rpow_def_of_pos ha0, mul_neg, mul_comm]
    rw [add_mul]
    exact h a ha _ _ (power_scale hθ hγ ha0) (Real.rpow_pos_of_pos ha0 _).le he _
      (ok a ha _ (Real.rpow_pos_of_pos ha0 _).le)

end ProtectiveWithdrawal.Cards
