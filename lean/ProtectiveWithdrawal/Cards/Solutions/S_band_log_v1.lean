module

public import ProtectiveWithdrawal.Cards.Theorems.T_band_log
public import ProtectiveWithdrawal.Cards.Theorems.T_bands
public import ProtectiveWithdrawal.Cards.Theorems.T_shrink
public import ProtectiveWithdrawal.Cards.Theorems.T_disc_mass
import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma logBound {a K d r H : ℕ} {δ : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hr : 0 < r) (hδ : 0 < δ) (hd : a ≤ (d + 1) * K)
    (bound : (δ ^ H) ^ (4 * r) ≤ (2 / ((d : ℝ) + 1)) ^ K) :
    ((K : ℝ) / (4 * (r : ℝ))) * (Real.log a - Real.log (2 * (K : ℝ))) ≤
      Real.log (1 / δ) * H := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hp : 0 < (d : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) zero_lt_one
  have ht : (a : ℝ) ≤ ((d : ℝ) + 1) * K := by exact_mod_cast hd
  have hl := Real.log_le_log (by exact_mod_cast ha : (0 : ℝ) < a) ht
  rw [Real.log_mul hp.ne' hK'.ne'] at hl
  have hb := Real.log_le_log (pow_pos (pow_pos hδ H) (4 * r)) bound
  rw [Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_div two_ne_zero hp.ne'] at hb
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hr'),
    one_div, Real.log_inv, Real.log_mul two_ne_zero hK'.ne']
  linarith only [hb, mul_le_mul_of_nonneg_left hl hK'.le]

/-- Use equal groups, leaving the remainder silent. At their full union
the discounted mass is at most one. The product bound and the strict
upper estimate for division with remainder give the result. -/
theorem S_band_log_v1 (bands : T_bands) (shrink : T_shrink) (mass : T_disc_mass) :
    T_band_log := by
  intro k a r hk ha hr odd size wide δ hδ hδ' b m H possible
  obtain ⟨μ, mech⟩ := possible
  have hK : 0 < PWWidth r := by unfold PWWidth; omega
  let d := a / PWWidth r
  have hd : 0 < d := Nat.div_pos wide hK
  have total : (∑ _ : Fin (PWWidth r), d) ≤ a := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
    exact Nat.div_mul_le_self a _
  obtain ⟨G, card, disj, single, test⟩ :=
    bands k a r hk ha hr odd size (fun _ => d) (fun _ => hd) total
  let A := Finset.univ.biUnion G
  have count (i) : (A ∩ G i).card = d := by
    have sub : G i ⊆ A := fun _ he => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, he⟩
    rw [Finset.inter_eq_right.mpr sub, card]
  have success : PWOfferSuccess a A := by
    apply (test A (Finset.Subset.refl _)).mpr
    intro i
    rw [← Finset.card_pos, count]
    exact hd
  have legal : PWReport a (some b) A := by
    cases b
    · exact ⟨single.1, trivial⟩
    · exact single
  obtain ⟨nonneg, _, _, upper⟩ := (mass k a H m δ hδ hδ' A success).1 _ (mech.1 A legal)
  have bound := shrink k a r hk ha hr odd size δ hδ hδ' b m H μ mech G disj single test A
    (Finset.Subset.refl _) success
  simp only [count, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at bound
  have rem : a < (d + 1) * PWWidth r :=
    (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self d)
  apply logBound (show 0 < a by omega) hK (show 0 < r by omega) hδ rem.le
  apply bound.trans
  exact mul_le_of_le_one_left
    (pow_nonneg (div_nonneg zero_le_two (add_nonneg (Nat.cast_nonneg _) zero_le_one)) _)
    (pow_le_one₀ (Finset.sum_nonneg fun S _ => nonneg S) upper)

end ProtectiveWithdrawal.Cards
