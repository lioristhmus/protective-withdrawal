module

public import ProtectiveWithdrawal.Cards.Theorems.T_erasure
public import ProtectiveWithdrawal.Cards.Theorems.T_exact_trace
public import ProtectiveWithdrawal.Cards.Theorems.T_positive_trace
public import ProtectiveWithdrawal.Cards.Theorems.T_single_trace
public import ProtectiveWithdrawal.Cards.Theorems.T_band_log
public import ProtectiveWithdrawal.Cards.Theorems.T_trace_log
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma trace_size (a r : ℕ) (hr : 3 ≤ r) (ho : r % 2 = 1) :
    1 ≤ PWSize a r ∧ 2 * PWSize a r + 1 = r * (2 * a + 1) := by
  unfold PWSize
  rw [show r * (2 * a + 1) = 2 * (r * a) + r by ring]
  omega

private lemma trace_least {a r H : ℕ} {mode : PWOfferMode} {δ η : ℝ}
    (h : PWTraceOK (PWSize a r) a r mode δ η H) :
    IsLeast {t | PWTraceOK (PWSize a r) a r mode δ η t} (PWTrace a r mode δ η) := by
  exact ⟨Nat.sInf_mem ⟨H, h⟩, fun _ ht => Nat.sInf_le ht⟩

/-- Round a common logarithmic threshold up once, allowing several
discount constraints to be enforced by the same deadline. -/
private lemma round_trace {δ L : ℝ} (hd : 0 < δ) (hp : 0 < Real.log (1 / δ))
    (hL : 0 ≤ L) :
    ∃ H : ℕ, (∀ x : ℝ, 0 < x → -Real.log x ≤ L → δ ^ H ≤ x) ∧
      Real.log (1 / δ) * H ≤ L + Real.log (1 / δ) := by
  let d := Real.log (1 / δ)
  refine ⟨⌈L / d⌉₊, ?_, ?_⟩
  · intro x hx h
    have hc := (div_le_iff₀ hp).mp (Nat.le_ceil (L / d))
    change L ≤ (⌈L / d⌉₊ : ℝ) * Real.log (1 / δ) at hc
    rw [one_div, Real.log_inv, mul_neg] at hc
    rw [← Real.log_le_log_iff (pow_pos hd _) hx, Real.log_pow]
    exact neg_le_neg_iff.mp (h.trans hc)
  · have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hL hp.le)) hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul, mul_comm] at h
    exact h.le

private lemma half_log : -Real.log (1 / 2) = Real.log 2 := by
  rw [one_div, Real.log_inv, neg_neg]

private lemma linear_trace (d r a : ℕ) (ha : 2 ≤ a) :
    ((d * ((4 * r * a + 1) * 4 ^ r) : ℕ) : ℝ) ≤
      ((d * ((4 * r + 1) * 4 ^ r) : ℕ) : ℝ) * (a : ℝ) := by
  rw [← Nat.cast_mul, Nat.cast_le]
  calc
    _ ≤ d * ((4 * r * a + a) * 4 ^ r) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left (by omega) _))
    _ = _ := by ring

private lemma log_count {a K : ℕ} {M : ℝ} (ha : (1 : ℝ) ≤ a) (hM : 2 ≤ M) :
    0 < M * (a : ℝ) ^ K ∧
    Real.log (M * (a : ℝ) ^ K) = Real.log M + (K : ℝ) * Real.log a ∧
    0 ≤ Real.log (M * (a : ℝ) ^ K) := by
  have hm : 1 ≤ M := by linarith only [hM]
  have hm0 := zero_lt_one.trans_le hm
  have ha0 := zero_lt_one.trans_le ha
  refine ⟨mul_pos hm0 (pow_pos ha0 _), ?_, Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ ha))⟩
  rw [Real.log_mul hm0.ne' (pow_pos ha0 _).ne', Real.log_pow]

/-- Away from the linear cutoff, absorb the fixed costs of the lottery
and the ceiling into a single copy of log a. -/
private lemma positive_deadline {a K : ℕ} {δ M η : ℝ}
    (hd : 0 < δ) (hp : 0 < Real.log (1 / δ)) (ha : (1 : ℝ) ≤ a)
    (hM : 2 ≤ M) (hlarge : Real.log M + Real.log (1 / δ) ≤ Real.log a)
    (he : 0 < η) (he1 : η ≤ 1) :
    ∃ H : ℕ, δ ^ H ≤ η / (M * (a : ℝ) ^ K) ∧
      (H : ℝ) ≤ ((K : ℝ) + 1) / Real.log (1 / δ) * (Real.log a + Real.log (1 / η)) := by
  obtain ⟨hpos, hlog, hnn⟩ := log_count (K := K) ha hM
  have ht := Real.log_nonneg ((one_le_div he).mpr he1)
  obtain ⟨H, hH, hu⟩ := round_trace hd hp (add_nonneg hnn ht)
  refine ⟨H, hH _ (div_pos he hpos) ?_, ?_⟩
  · rw [Real.log_div he.ne' hpos.ne', one_div, Real.log_inv]
    linarith only
  · rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    rw [hlog] at hu
    linarith only [hu, hlarge, mul_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K) ht]

private lemma single_deadline {a K : ℕ} {δ M v : ℝ} (hd : 0 < δ)
    (hp : 0 < Real.log (1 / δ)) (ha : (1 : ℝ) ≤ a) (hM : 2 ≤ M) (hv : 0 < v) :
    ∃ H : ℕ, δ ^ H ≤ 1 / 2 ∧ δ ^ H ≤ (M * (a : ℝ) ^ K) ^ (-1 / v) ∧
      Real.log (1 / δ) * H ≤ (K : ℝ) / v * Real.log a +
        (Real.log 2 + Real.log M / v + Real.log (1 / δ)) := by
  obtain ⟨hpos, hlog, hnn⟩ := log_count (K := K) ha hM
  have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hn := div_nonneg hnn hv.le
  obtain ⟨H, hH, hu⟩ := round_trace hd hp (add_nonneg h2 hn)
  refine ⟨H, hH _ (by norm_num) (half_log.le.trans (le_add_of_nonneg_right hn)),
    hH _ (Real.rpow_pos_of_pos hpos _) ?_, ?_⟩
  · rw [Real.log_rpow hpos, neg_div, neg_mul, neg_neg, div_mul_eq_mul_div, one_mul]
    exact le_add_of_nonneg_left h2
  · rw [hlog, add_div] at hu
    rw [div_mul_eq_mul_div]
    linarith only [hu]

/-- Attain both infima by exact agreement. In the unrestricted model
switch to the positive lottery below the cutoff, applying both lower
estimates at the attained deadline. In the single-offer model compare
the rounded lottery with the band bound for the same list rule. -/
theorem S_erasure_v1 (hexact : T_exact_trace) (hpositive : T_positive_trace)
    (hsingle : T_single_trace) (hband : T_band_log) (hlower : T_trace_log) : T_erasure := by
  unfold T_erasure
  intro r hr ho δ hd hd1 v K lambda0 ind single
  have hp : 0 < lambda0 := Real.log_pos ((one_lt_div hd).mpr hd1)
  obtain ⟨d, hd', _⟩ := round_trace hd hp (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hhalf := hd' _ (by norm_num : (0 : ℝ) < 1 / 2) half_log.le
  have feasible (a : ℕ) (ha : 2 ≤ a) (η : ℝ) (he : 0 ≤ η) (b : Bool) :
      PWTraceOK (PWSize a r) a r (some b) δ η (d * ((4 * r * a + 1) * 4 ^ r)) := by
    obtain ⟨hk, hkr⟩ := trace_size a r hr ho
    exact hexact _ a r hk ha hr ho hkr δ η hd hd1 he d hhalf b
  have least (a : ℕ) (ha : 2 ≤ a) (η : ℝ) (he : 0 ≤ η) (b : Bool) :=
    trace_least (feasible a ha η he b)
  obtain ⟨⟨c, hc, N, hN, hlo⟩, hpow⟩ := hlower r hr ho δ hd hd1
  refine ⟨fun a ha η he => ⟨least a ha η he false, least a ha η he true⟩, ?_, ?_, ?_⟩
  · obtain ⟨M, hM, hpos⟩ := hpositive r hr ho
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (Real.log M + lambda0))
    let A : ℝ := ((d * ((4 * r + 1) * 4 ^ r) : ℕ) : ℝ)
    let B := (K + 1) / lambda0
    have hB : 0 < B := by unfold B K; positivity
    refine ⟨c, max A B, hc, hB.trans_le (le_max_right _ _), max N n,
      hN.trans (le_max_left _ _), ?_⟩
    intro a ha η he he1 scale
    obtain ⟨haN, han⟩ := max_le_iff.mp ha
    have ha2 := hN.trans haN
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hi := least a ha2 η he false
    refine ⟨hlo a haN η he he1 _ hi.1, ?_⟩
    by_cases hcut : PWTraceCutoff a η = (a : ℝ)
    · have hs : (a : ℝ) ≤ scale := by
        unfold scale
        rw [hcut]
        exact le_add_of_nonneg_left (Real.log_nonneg ha1)
      exact (Nat.cast_le.mpr (hi.2 (feasible a ha2 η he false))).trans
        ((linear_trace d r a ha2).trans
          (mul_le_mul (le_max_left A B) hs (Nat.cast_nonneg _) (hB.le.trans (le_max_right _ _))))
    · have he0 : η ≠ 0 := fun e => hcut (by simp [PWTraceCutoff, e])
      have hep := he.lt_of_ne (Ne.symm he0)
      have hsmall : Real.log (1 / η) ≤ a := le_of_not_ge fun h =>
        hcut (by rw [PWTraceCutoff, ite_eq_right he0, min_eq_left h])
      have hs : scale = Real.log a + Real.log (1 / η) := by
        unfold scale
        rw [PWTraceCutoff, ite_eq_right he0, min_eq_right hsmall]
      have hlarge := (Real.le_log_iff_exp_le (zero_lt_one.trans_le ha1)).mpr
        (hn.le.trans (Nat.cast_le.mpr han))
      obtain ⟨H, hH, hu⟩ := positive_deadline (K := PWWidth r) hd hp ha1 hM hlarge hep he1
      obtain ⟨hk, hkr⟩ := trace_size a r hr ho
      have ok := hpos _ a hk ha2 hkr δ η hd hd1 hep he1 H hH
      rw [hs]
      exact (Nat.cast_le.mpr (hi.2 ok)).trans (hu.trans
        (mul_le_mul_of_nonneg_right (le_max_right A B)
          (add_nonneg (Real.log_nonneg ha1) (Real.log_nonneg ((one_le_div hep).mpr he1)))))
  · intro γ hγ
    obtain ⟨C, hC, n, hn, h⟩ := hpow γ hγ
    refine ⟨C, hC, n, hn, ?_⟩
    intro a ha
    exact h a ha _ (least a (hn.trans ha) _ (Real.rpow_nonneg (Nat.cast_nonneg _) _) false).1
  · obtain ⟨M, hM, hpos⟩ := hsingle r hr ho
    have hw : 2 ≤ PWWidth r := by unfold PWWidth; omega
    have hv : 0 < v := by unfold v; exact_mod_cast (show 0 < 4 * r by omega)
    let L := K / v * Real.log (2 * K)
    let U := Real.log 2 + Real.log M / v + lambda0
    refine ⟨max L (max U 0), (le_max_right U 0).trans (le_max_right _ _), PWWidth r, hw, ?_⟩
    intro a ha η he
    have ha2 := hw.trans ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    obtain ⟨hk, hkr⟩ := trace_size a r hr ho
    obtain ⟨H, hH, hdisc, hu⟩ := single_deadline (K := PWWidth r) hd hp ha1 hM hv
    have ok := hpos _ a hk ha2 hkr δ η hd hd1 he H hH hdisc
    have hs := trace_least ok
    have good : PWDelayOK (PWSize a r) a r PWOfferMode.single true δ (single a η) := by
      obtain ⟨μ, hm, _⟩ := hs.1
      exact ⟨μ, hm⟩
    have hl : K / v * (Real.log a - Real.log (2 * K)) ≤ lambda0 * (single a η : ℝ) :=
      hband _ a r hk ha2 hr ho hkr ha δ hd hd1 true true _ good
    have hu' : lambda0 * (single a η : ℝ) ≤ K / v * Real.log a + U :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs.2 ok)) hp.le).trans hu
    rw [abs_le]
    constructor
    · apply le_trans (neg_le_neg (le_max_left L _))
      unfold L
      linarith only [hl]
    · exact (sub_le_iff_le_add'.mpr hu').trans
        ((le_max_left U 0).trans (le_max_right _ _))

end ProtectiveWithdrawal.Cards
