module

public import ProtectiveWithdrawal.Cards.Theorems.T_positive_trace
public import ProtectiveWithdrawal.Cards.Theorems.T_list_count
public import ProtectiveWithdrawal.Cards.Theorems.T_uniform_trace
public import ProtectiveWithdrawal.Cards.Theorems.T_offer_tools
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma listMem {k a : ℕ} {S A : Finset (PWReader k)} :
    S ∈ PWLists a true A ↔ S ⊆ A ∧ PWMinimalList a S := by
  simp [PWLists]

-- Every successful report has a mean in [d, η], so even the largest
-- change leaves room for the normalization of the two-date lottery.
private lemma meanChange {d η x y : ℝ} (hd : 0 ≤ d) (hη : η ≤ 1)
    (hx : d ≤ x ∧ x ≤ η) (hy : d ≤ y ∧ y ≤ η) :
    |x - y| ≤ η * (1 - d) := by
  calc
    _ ≤ η - d := abs_sub_le_iff.mpr ⟨sub_le_sub hx.2 hy.1, sub_le_sub hy.2 hx.1⟩
    _ ≤ η * (1 - d) := by
      rw [mul_sub, mul_one]
      exact sub_le_sub_left (mul_le_of_le_one_left hd hη) η

/-- Give each available minimal list the same discounted weight η/M.
Suppression removes only nonnegative contributions from each payoff.
Use the feasible range of the mean to control every successful deletion. -/
theorem S_positive_trace_v1 (count : T_list_count) (uniform : T_uniform_trace)
    (offers : T_offer_tools) : T_positive_trace := by
  intro r hr hodd
  obtain ⟨C, hC, bound⟩ := count r hr hodd
  refine ⟨C, hC, ?_⟩
  intro k a hk ha hsize δ η hδ hδ1 hη hη1 H hH
  obtain ⟨_, mono, minimal, charges, _⟩ := offers k a r hk ha hr hodd hsize
  let M := C * (a : ℝ) ^ PWWidth r
  let c := η / M
  let s := fun A : Finset (PWReader k) => ((PWLists a true A).card : ℝ)
  let x := fun A => c * s A
  have ha1 : 1 ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have hC1 : 1 < C := one_lt_two.trans_le hC
  have hM1 : 1 < M := hC1.trans_le
    (le_mul_of_one_le_right (zero_le_one.trans hC1.le) (one_le_pow₀ ha1))
  have hM : 0 < M := zero_lt_one.trans hM1
  have hc : 0 ≤ c := div_nonneg hη.le hM.le
  have hd : δ ^ H < 1 := hH.trans_lt ((div_lt_one₀ hM).mpr (hη1.trans_lt hM1))
  have one (A : Finset (PWReader k)) (ok : PWOfferSuccess a A) : 1 ≤ s A := by
    obtain ⟨S, sub, hmin⟩ := minimal A ok
    have hu : (PWLists a true A).Nonempty := ⟨S, listMem.mpr ⟨sub, hmin⟩⟩
    have hs : 1 ≤ (PWLists a true A).card := Finset.card_pos.mpr hu
    change (1 : ℝ) ≤ ((PWLists a true A).card : ℝ)
    exact_mod_cast hs
  have bounds (A : Finset (PWReader k)) (legal : A ⊆ PWNames k a)
      (ok : PWOfferSuccess a A) : δ ^ H ≤ x A ∧ x A ≤ η := by
    refine ⟨hH.trans (le_mul_of_one_le_right hc (one A ok)), ?_⟩
    calc
      x A ≤ c * M := mul_le_mul_of_nonneg_left ((bound k a hk ha hsize A legal).1) hc
      _ = η := div_mul_cancel₀ _ hM.ne'
  have weight (A : Finset (PWReader k)) (ok : PWOfferSuccess a A) : x A / s A = c :=
    mul_div_cancel_right₀ c (zero_lt_one.trans_le (one A ok)).ne'
  refine uniform k a r false δ η H hk ha hr hodd hsize hδ hδ1 hη.le hd x ?_ ?_ ?_
  · intro A legal ok
    have hx := bounds A legal.1 ok
    exact ⟨hx.1, hx.2.trans hη1⟩
  · intro A B j legalA _ hides okB
    have sub : PWLists a true B ⊆ PWLists a true A := by
      intro S hs
      obtain ⟨hS, hmin⟩ := listMem.mp hs
      exact listMem.mpr ⟨hS.trans hides.1, hmin⟩
    rw [weight B okB, weight A (mono B A hides.1 okB)]
    apply mul_le_mul_of_nonneg_left _ hc
    apply Finset.sum_le_sum_of_subset_of_nonneg sub
    intro S hs _
    have cost := (charges S ((listMem.mp hs).1.trans legalA.1)).2.1 j
    apply sub_nonneg.mpr
    exact_mod_cast (show PWCharge a S j ≤ 4 * r by omega)
  · intro A legal ok e _ ok'
    exact meanChange (pow_nonneg hδ.le H) hη1 (bounds A legal.1 ok)
      (bounds (A.erase e) ((Finset.erase_subset _ _).trans legal.1) ok')

end ProtectiveWithdrawal.Cards
