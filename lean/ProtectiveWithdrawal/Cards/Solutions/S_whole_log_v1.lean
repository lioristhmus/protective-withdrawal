module

public import ProtectiveWithdrawal.Cards.Theorems.T_whole_log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma factor_pos {x : ℝ} (hx : 2 ≤ x) : 0 < 1 - 1 / (2 * x) :=
  sub_pos.mpr ((div_lt_one₀ (by linarith : 0 < 2 * x)).mpr (by linarith))

private lemma log_step {x : ℝ} (hx : 2 ≤ x) :
    Real.log (x + 1) - Real.log x ≤ 2 * -Real.log (1 - 1 / (2 * x)) ∧
    2 * -Real.log (1 - 1 / (2 * x)) ≤ Real.log x - Real.log (x - 1) := by
  have hp : 0 < x := by linarith
  have hm : 0 < x - 1 := by linarith
  have hq : 0 < x + 1 := by linarith
  have lo : (x - 1) / x ≤ (1 - 1 / (2 * x)) ^ 2 := by
    field_simp
    nlinarith
  have hi : (1 - 1 / (2 * x)) ^ 2 ≤ x / (x + 1) := by
    field_simp
    nlinarith
  have hl := Real.log_le_log (div_pos hm hp) lo
  have hu := Real.log_le_log (pow_pos (factor_pos hx) 2) hi
  rw [Real.log_div hm.ne' hp.ne', Real.log_pow, Nat.cast_two] at hl
  rw [Real.log_div hp.ne' hq.ne', Real.log_pow, Nat.cast_two] at hu
  constructor <;> linarith

private lemma log_sum_bounds (a : ℕ) (ha : 1 ≤ a) :
    Real.log ((a : ℝ) + 1) - Real.log 2 ≤
      2 * (∑ s ∈ Finset.Icc 2 a, -Real.log (1 - 1 / (2 * (s : ℝ)))) ∧
    2 * (∑ s ∈ Finset.Icc 2 a, -Real.log (1 - 1 / (2 * (s : ℝ)))) ≤ Real.log a := by
  induction a, ha using Nat.le_induction with
  | base =>
    norm_num [Finset.Icc_eq_empty_of_lt (show (1 : ℕ) < 2 by decide)]
  | succ k hk ih =>
    have hI : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hI, Finset.sum_insert (by simp)]
    have hk' : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show 2 ≤ k + 1 by omega)
    obtain ⟨low, high⟩ := log_step hk'
    rw [add_sub_cancel_right] at high
    rw [Nat.cast_add_one]
    constructor <;> linarith [ih.1, ih.2]

/-- Take logarithms of the positive product. Bound its negative logarithm
by telescoping the two adjacent log differences, then allow one extra
period for rounding. -/
theorem S_whole_log_v1 : T_whole_log := by
  unfold T_whole_log
  intro δ hδ hδ1 lambda0
  have hp : 0 < lambda0 := Real.log_pos ((one_lt_div hδ).mpr hδ1)
  refine ⟨hp, lambda0 + Real.log 2 / 2, ?_⟩
  intro a ha N
  let L := ∑ s ∈ Finset.Icc 2 a, -Real.log (1 - 1 / (2 * (s : ℝ)))
  change _ ∧ |lambda0 * (⌈L / lambda0⌉₊ : ℝ) - (1 / 2) * Real.log a| ≤ _
  constructor
  · intro H
    have hf : ∀ s ∈ Finset.Icc 2 a, 0 < 1 - 1 / (2 * (s : ℝ)) := by
      intro s hs
      exact factor_pos (by exact_mod_cast (Finset.mem_Icc.mp hs).1)
    have hp' : 0 < ∏ s ∈ Finset.Icc 2 a, (1 - 1 / (2 * (s : ℝ))) := Finset.prod_pos hf
    have he : lambda0 = -Real.log δ := by
      unfold lambda0
      rw [one_div, Real.log_inv]
    unfold N
    rw [← Real.log_le_log_iff (pow_pos hδ H) hp', Real.log_pow,
      Real.log_prod (fun s hs => (hf s hs).ne'), Nat.ceil_le, div_le_iff₀ hp,
      Finset.sum_neg_distrib, he, mul_neg, neg_le_neg_iff]
  · have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have ha0 : (0 : ℝ) < a := by linarith
    have h1 := Real.log_le_log ha0 (show (a : ℝ) ≤ (a : ℝ) + 1 by linarith)
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) ha'
    have h3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have bounds : Real.log ((a : ℝ) + 1) - Real.log 2 ≤ 2 * L ∧
        2 * L ≤ Real.log a := log_sum_bounds a (by omega)
    have hL : 0 ≤ L := by linarith [bounds.1]
    have hlow := (div_le_iff₀ hp).mp (Nat.le_ceil (L / lambda0))
    have hhigh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hL hp.le)) hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hhigh
    rw [abs_le]
    constructor <;> linarith [bounds.1, bounds.2]

end ProtectiveWithdrawal.Cards
