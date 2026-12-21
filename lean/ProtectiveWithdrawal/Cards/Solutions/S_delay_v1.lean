module

public import ProtectiveWithdrawal.Cards.Theorems.T_delay
public import ProtectiveWithdrawal.Cards.Theorems.T_whole_log
public import ProtectiveWithdrawal.Cards.Theorems.T_whole_policy
public import ProtectiveWithdrawal.Cards.Theorems.T_two_offers
public import ProtectiveWithdrawal.Cards.Theorems.T_band_log
public import ProtectiveWithdrawal.Cards.Theorems.T_tree_policy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

open Filter

private lemma size_conditions (a r : ℕ) (hr : 3 ≤ r) (ho : r % 2 = 1) :
    1 ≤ PWSize a r ∧ 2 * PWSize a r + 1 = r * (2 * a + 1) := by
  unfold PWSize
  rw [show r * (2 * a + 1) = 2 * (r * a) + r by ring]
  omega

private lemma delay_least {a r H : ℕ} {mode : PWOfferMode} {m : Bool} {δ : ℝ}
    (h : PWDelayOK (PWSize a r) a r mode m δ H) :
    IsLeast {t | PWDelayOK (PWSize a r) a r mode m δ t} (PWDelay a r mode m δ) := by
  exact ⟨Nat.sInf_mem ⟨H, h⟩, fun _ ht => Nat.sInf_le ht⟩

private lemma rounded_discount {a : ℕ} (ha : 2 ≤ a) {M c δ : ℝ} (hM : 1 ≤ M)
    (hc : 0 ≤ c) (hd : 0 < δ) (hp : 0 < Real.log (1 / δ)) :
    ∃ H : ℕ, δ ^ H ≤ (a : ℝ) ^ (-c) / M ∧
      Real.log (1 / δ) * H ≤ c * Real.log a + Real.log M + Real.log (1 / δ) := by
  let L := c * Real.log a + Real.log M
  let d := Real.log (1 / δ)
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have ha0 := zero_lt_one.trans_le ha'
  have hM0 := zero_lt_one.trans_le hM
  have hL : 0 ≤ L :=
    add_nonneg (mul_nonneg hc (Real.log_nonneg ha')) (Real.log_nonneg hM)
  refine ⟨⌈L / d⌉₊, ?_, ?_⟩
  · have h := (div_le_iff₀ hp).mp (Nat.le_ceil (L / d))
    rw [← Real.log_le_log_iff (pow_pos hd _) (div_pos (Real.rpow_pos_of_pos ha0 _) hM0),
      Real.log_pow, Real.log_div (Real.rpow_pos_of_pos ha0 _).ne' hM0.ne',
      Real.log_rpow ha0]
    change L ≤ (⌈L / d⌉₊ : ℝ) * Real.log (1 / δ) at h
    rw [one_div, Real.log_inv] at h
    unfold L at h ⊢
    linarith only [h]
  · have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hL hp.le)) hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul, mul_comm] at h
    exact h.le

private lemma scaled_limit (f : ℕ → ℕ) (d c C : ℝ) (N : ℕ)
    (hb : ∀ a : ℕ, N ≤ a → |d * (f a : ℝ) - c * Real.log a| ≤ C) :
    Tendsto (fun a : ℕ => d * (f a : ℝ) / Real.log a) atTop (nhds c) := by
  have hlog : Tendsto (fun a : ℕ => Real.log a) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun a : ℕ => C / Real.log a) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hconst : Tendsto (fun _ : ℕ => c) atTop (nhds c) := tendsto_const_nhds
  have hlo := hconst.sub hzero
  have hhi := hconst.add hzero
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop N, hlog.eventually (eventually_gt_atTop 0)] with a ha hp
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [(abs_le.mp (hb a ha)).1]
  · filter_upwards [eventually_ge_atTop N, hlog.eventually (eventually_gt_atTop 0)] with a ha hp
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [(abs_le.mp (hb a ha)).2]

/-- Match the whole-department necessity and sufficiency thresholds. Round the
tree threshold up once for both individual rules and compare the least deadlines
with the band lower bound. Normalize by log a to take the ratio. -/
theorem S_delay_v1 (hlog : T_whole_log) (hpolicy : T_whole_policy)
    (htwo : T_two_offers) (hband : T_band_log) (htree : T_tree_policy) : T_delay := by
  unfold T_delay
  intro δ hd hd1 d
  obtain ⟨hp, Cw, hw⟩ := hlog δ hd hd1
  refine ⟨hp, Cw, 2, le_rfl, ?_⟩
  intro r hr ho whole ind
  obtain ⟨M, hM, htree'⟩ := htree r hr ho
  let c := (PWWidth r : ℝ) / (4 * (r : ℝ))
  have hc : 0 ≤ c := by unfold c; positivity
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have he : c = 1 - 1 / (2 * (r : ℝ)) := by
    unfold c PWWidth
    rw [Nat.cast_sub (by omega : 2 ≤ 4 * r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_two]
    field_simp
    ring
  let deadline := fun a : ℕ =>
    ⌈(∑ s ∈ Finset.Icc 2 a, -Real.log (1 - 1 / (2 * (s : ℝ)))) / d⌉₊
  have wh (a : ℕ) (ha : 2 ≤ a) :
      IsLeast {H | PWDelayOK (PWSize a r) a r PWOfferMode.whole false δ H} (whole a) ∧
      whole a = deadline a := by
    obtain ⟨hk, hkr⟩ := size_conditions a r hr ho
    have iffH (H : ℕ) :
        PWDelayOK (PWSize a r) a r PWOfferMode.whole false δ H ↔ deadline a ≤ H :=
      (hpolicy _ a r δ H hk ha hr ho hkr hd hd1).1.trans ((hw a ha).1 H)
    have h := (iffH (deadline a)).mpr le_rfl
    have least := delay_least h
    exact ⟨least, le_antisymm (least.2 h) ((iffH _).mp least.1)⟩
  have ih (a : ℕ) (ha : 2 ≤ a) (m : Bool) :
      IsLeast {H | PWDelayOK (PWSize a r) a r PWOfferMode.individual m δ H} (ind a m) ∧
      d * (ind a m : ℝ) ≤ c * Real.log a + Real.log M + d := by
    obtain ⟨hk, hkr⟩ := size_conditions a r hr ho
    obtain ⟨H, hH, hu⟩ := rounded_discount ha hM hc hd hp
    have h := htree' _ a hk ha hkr δ hd hd1 H hH m
    have least := delay_least h
    exact ⟨least, (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (least.2 h)) hp.le).trans hu⟩
  have equal : whole 2 = ind 2 false := by
    obtain ⟨hk, hkr⟩ := size_conditions 2 r hr ho
    have pol := fun H => hpolicy _ 2 r δ H hk le_rfl hr ho hkr hd hd1
    have lw := (wh 2 le_rfl).1
    have li := (ih 2 le_rfl false).1
    apply le_antisymm
    · exact lw.2 ((pol _).1.mpr ((pol _).2 false li.1))
    · have h := (pol _).1.mp lw.1
      norm_num [Finset.Icc_self] at h
      exact li.2 (htwo _ r δ _ hk hr ho hkr hd hd1 h)
  have bw (a : ℕ) (ha : 2 ≤ a) : |d * (whole a : ℝ) - (1 / 2) * Real.log a| ≤ Cw := by
    rw [(wh a ha).2]
    exact (hw a ha).2
  let Ci := max (c * Real.log (2 * (PWWidth r : ℝ))) (Real.log M + d)
  have hw2 : 2 ≤ PWWidth r := by unfold PWWidth; omega
  have bi (a : ℕ) (ha : PWWidth r ≤ a) (m : Bool) :
      |d * (ind a m : ℝ) - (1 - 1 / (2 * (r : ℝ))) * Real.log a| ≤ Ci := by
    obtain ⟨hk, hkr⟩ := size_conditions a r hr ho
    obtain ⟨least, hu⟩ := ih a (hw2.trans ha) m
    have hl : c * (Real.log a - Real.log (2 * (PWWidth r : ℝ))) ≤ d * (ind a m : ℝ) :=
      hband _ a r hk (hw2.trans ha) hr ho hkr ha δ hd hd1 false m _ least.1
    rw [← he, abs_le]
    constructor
    · apply le_trans (neg_le_neg (le_max_left _ _))
      linarith only [hl]
    · apply le_trans _ (le_max_right _ _)
      linarith only [hu]
  refine ⟨fun a ha => ⟨(wh a ha).1, fun m => (ih a ha m).1, (wh a ha).2⟩,
    equal, bw, ⟨Ci, PWWidth r, hw2, bi⟩, ?_⟩
  have tw := scaled_limit whole d (1 / 2) Cw 2 bw
  have ti := scaled_limit (fun a => ind a false) d (1 - 1 / (2 * (r : ℝ))) Ci
    (PWWidth r) (fun a ha => bi a ha false)
  have ht := ti.div tw (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have ratio : (1 - 1 / (2 * (r : ℝ))) / (1 / 2) = 2 - 1 / (r : ℝ) := by
    field_simp
  rw [ratio] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with a ha
  have hla := Real.log_pos (show (1 : ℝ) < a by exact_mod_cast ha)
  change d * (ind a false : ℝ) / Real.log a / (d * (whole a : ℝ) / Real.log a) = _
  rw [div_div_div_cancel_right₀ hla.ne', mul_div_mul_left _ _ hp.ne']

end ProtectiveWithdrawal.Cards
