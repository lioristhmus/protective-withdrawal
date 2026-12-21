module

public import ProtectiveWithdrawal.Cards.Theorems.T_single_trace
public import ProtectiveWithdrawal.Cards.Theorems.T_list_count
public import ProtectiveWithdrawal.Cards.Theorems.T_uniform_trace
public import ProtectiveWithdrawal.Cards.Theorems.T_offer_tools
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k a n : ℕ} {M s t : ℝ}

private noncomputable def mean (n : ℕ) (M s : ℝ) : ℝ :=
  (s / M) ^ ((n : ℝ)⁻¹)

private lemma meanOne (r : ℕ) (u : ℝ) :
    u ^ (-1 / (4 * (r : ℝ))) = mean (4 * r) u 1 := by
  rw [mean, Nat.cast_mul, Nat.cast_ofNat, neg_div, one_div,
    Real.rpow_neg_eq_inv_rpow, one_div]

private lemma meanPow (hn : n ≠ 0) (hM : 0 < M) (hs : 0 ≤ s) :
    mean n M s ^ n = s / M :=
  Real.rpow_inv_natCast_pow (div_nonneg hs hM.le) hn

private lemma meanMono (n : ℕ) (hM : 0 < M) (ht : 0 ≤ t) (hts : t ≤ s) :
    mean n M t ≤ mean n M s :=
  Real.rpow_le_rpow (div_nonneg ht hM.le) (div_le_div_of_nonneg_right hts hM.le)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

-- Bernoulli at the ratio of the two discounts gives the payoff bound.
private lemma tangent (hn : n ≠ 0) (hM : 0 < M) (hs : 0 < s) (ht : 0 < t) :
    mean n M t * n ≤ mean n M s / s * (s * (n - 1 : ℝ) + t) := by
  have hx : 0 < mean n M s := Real.rpow_pos_of_pos (div_pos hs hM) _
  have hy : 0 < mean n M t := Real.rpow_pos_of_pos (div_pos ht hM) _
  have h := one_add_mul_sub_le_pow
    (show -1 ≤ mean n M t / mean n M s from
      (neg_nonpos.mpr zero_le_one).trans (div_pos hy hx).le) n
  rw [div_pow, meanPow hn hM ht.le, meanPow hn hM hs.le,
    div_div_div_cancel_right₀ hM.ne'] at h
  have h' : mean n M t / mean n M s * n ≤ (n - 1 : ℝ) + t / s := by
    linarith only [h]
  calc
    _ = mean n M s * (mean n M t / mean n M s * n) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hx.ne']
    _ ≤ mean n M s * ((n - 1 : ℝ) + t / s) := mul_le_mul_of_nonneg_left h' hx.le
    _ = _ := by
      rw [mul_add, mul_add, ← mul_assoc, div_mul_cancel₀ _ hs.ne',
        ← mul_div_assoc, div_mul_eq_mul_div]

-- Raise the difference to the integral power before using the count
-- of lost lists. This estimate also holds when no list survives.
private lemma difference {u : ℝ} (hn : n ≠ 0) (hM : 0 < M) (hu : 0 < u)
    (ht : 0 ≤ t) (hts : t ≤ s) (loss : s - t ≤ M / ((2 : ℝ) ^ n * u)) :
    |mean n M s - mean n M t| ≤ mean n u 1 / 2 := by
  have hd := sub_nonneg.mpr (meanMono n hM ht hts)
  have ht' : 0 ≤ mean n M t := Real.rpow_nonneg (div_nonneg ht hM.le) _
  have hu' : 0 ≤ mean n u 1 := Real.rpow_nonneg (div_nonneg zero_le_one hu.le) _
  rw [abs_of_nonneg hd]
  apply (pow_le_pow_iff_left₀ hd (div_nonneg hu' zero_le_two) hn).mp
  have h := pow_add_pow_le hd ht' hn
  rw [sub_add_cancel, meanPow hn hM ht, meanPow hn hM (ht.trans hts)] at h
  calc
    _ ≤ s / M - t / M := le_sub_iff_add_le.mpr h
    _ = (s - t) / M := (sub_div _ _ _).symm
    _ ≤ M / ((2 : ℝ) ^ n * u) / M := div_le_div_of_nonneg_right loss hM.le
    _ = _ := by
      rw [div_div_cancel_left' hM.ne', div_pow, meanPow hn hu zero_le_one,
        ← div_mul_eq_div_div, mul_comm u, one_div]

private lemma listMem {S A : Finset (PWReader k)} :
    S ∈ PWLists a true A ↔ S ⊆ A ∧ PWMinimalList a S := by
  simp [PWLists]

private lemma listsMono {A B : Finset (PWReader k)} (sub : B ⊆ A) :
    PWLists a true B ⊆ PWLists a true A := by
  intro S h
  obtain ⟨hS, hm⟩ := listMem.mp h
  exact listMem.mpr ⟨hS.trans sub, hm⟩

-- Every surviving list has charge zero for the omitting department.
-- Every other list has charge at most one.
private lemma chargeBound {A B : Finset (PWReader k)} {j : Fin a}
    (hA : PWReport a PWOfferMode.single A) (hide : PWHides a A B j)
    (hne : A ≠ B) (v : ℝ) :
    (PWLists a true A).card * (v - 1) + (PWLists a true B).card ≤
      ∑ S ∈ PWLists a true A, (v - (PWCharge a S j : ℝ)) := by
  obtain ⟨e, he⟩ := Finset.sdiff_nonempty.mpr fun hs =>
    hne (Finset.Subset.antisymm hs hide.1)
  have hj := hide.2 he
  obtain ⟨hea, heb⟩ := Finset.mem_sdiff.mp he
  calc
    _ = ∑ S ∈ PWLists a true A,
        ((v - 1) + if S ∈ PWLists a true B then 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole,
        Finset.filter_mem_eq_of_subset (listsMono (a := a) hide.1)]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro S hs
      by_cases hb : S ∈ PWLists a true B
      · have hempty : S ∩ PWDept k a j.val = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro f hf
          obtain ⟨hfS, hfj⟩ := Finset.mem_inter.mp hf
          have eq : f = e := Finset.card_le_one_iff.mp (hA.2 j)
            (Finset.mem_inter.mpr ⟨(listMem.mp hs).1 hfS, hfj⟩)
            (Finset.mem_inter.mpr ⟨hea, hj⟩)
          exact heb (eq ▸ (listMem.mp hb).1 hfS)
        simp [hb, PWCharge, hempty]
      · rw [ite_eq_right hb, add_zero]
        have hle : PWCharge a S j ≤ 1 :=
          (Finset.card_le_card (Finset.inter_subset_inter_right (listMem.mp hs).1)).trans
            (hA.2 j)
        exact sub_le_sub_left (by exact_mod_cast hle) v

private lemma compare {A B : Finset (PWReader k)} {j : Fin a}
    (hA : PWReport a PWOfferMode.single A) (hide : PWHides a A B j)
    (hn : n ≠ 0) (hM : 0 < M) (ht : 0 < ((PWLists a true B).card : ℝ)) :
    let U := fun D : Finset (PWReader k) => PWLists a true D
    let size := fun D => ((U D).card : ℝ)
    mean n M (size B) / size B * (∑ S ∈ U B, ((n : ℝ) - PWCharge a S j)) ≤
      mean n M (size A) / size A * (∑ S ∈ U A, ((n : ℝ) - PWCharge a S j)) := by
  intro U size
  by_cases h : A = B
  · subst A
    exact le_rfl
  have hs : 0 < size A := ht.trans_le (Nat.cast_le.mpr (Finset.card_le_card
    (listsMono (a := a) hide.1)))
  have pos (D) (hD : 0 < size D) : 0 ≤ mean n M (size D) / size D :=
    div_nonneg (Real.rpow_nonneg (div_nonneg hD.le hM.le) _) hD.le
  calc
    _ ≤ mean n M (size B) / size B * ∑ _S ∈ U B, (n : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun S _ => sub_le_self _ (Nat.cast_nonneg _)) (pos B ht)
    _ = mean n M (size B) * n := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ ht.ne']
    _ ≤ mean n M (size A) / size A * (size A * (n - 1 : ℝ) + size B) :=
      tangent hn hM hs ht
    _ ≤ _ := mul_le_mul_of_nonneg_left (chargeBound hA hide h (n : ℝ)) (pos A hs)

/-- Choose a minimal list uniformly and use the root of the normalized
list count as mean discount. Bernoulli bounds the gain from hiding the
only offer. The one-name count controls the variation of the date law. -/
theorem S_single_trace_v1 (count : T_list_count) (uniform : T_uniform_trace)
    (offers : T_offer_tools) : T_single_trace := by
  intro r hr odd
  obtain ⟨C, hC, bound⟩ := count r hr odd
  refine ⟨C, hC, ?_⟩
  intro k a hk ha eq δ η hδ hδ' hη H half small
  let M := C * (a : ℝ) ^ PWWidth r
  let size := fun A : Finset (PWReader k) => ((PWLists a true A).card : ℝ)
  have hn : 4 * r ≠ 0 := by omega
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM : 0 < M := mul_pos (lt_of_lt_of_le zero_lt_two hC) (pow_pos ha' _)
  rw [meanOne] at hη small
  have hη' : 0 ≤ η :=
    (Real.rpow_nonneg (div_nonneg zero_le_one ha'.le) _).trans hη
  obtain ⟨_, _, minimal, _, _⟩ := offers k a r hk ha hr odd eq
  have one (A : Finset (PWReader k)) (ok : PWOfferSuccess a A) : 1 ≤ size A := by
    obtain ⟨S, sub, hm⟩ := minimal A ok
    have h : 1 ≤ (PWLists a true A).card :=
      Finset.card_pos.mpr ⟨S, listMem.mpr ⟨sub, hm⟩⟩
    unfold size
    exact_mod_cast h
  specialize bound k a hk ha eq
  refine uniform k a r true δ η H hk ha hr odd eq hδ hδ' hη'
    (half.trans_lt (by norm_num)) (fun A => mean (4 * r) M (size A)) ?_ ?_ ?_
  · intro A hA ok
    refine ⟨small.trans (meanMono _ hM zero_le_one (one A ok)), ?_⟩
    exact Real.rpow_le_one (div_nonneg (Nat.cast_nonneg _) hM.le)
      ((div_le_one₀ hM).mpr (bound A hA.1).1) (inv_nonneg.mpr (Nat.cast_nonneg _))
  · intro A B j hA _ hide ok
    have h := compare hA hide hn hM (zero_lt_one.trans_le (one B ok))
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  · intro A hA _ e he _
    have sub : size (A.erase e) ≤ size A :=
      Nat.cast_le.mpr (Finset.card_le_card (listsMono (Finset.erase_subset e A)))
    calc
      _ ≤ mean (4 * r) a 1 / 2 :=
        difference hn hM ha' (Nat.cast_nonneg _) sub ((bound A hA.1).2 e he)
      _ ≤ η / 2 := div_le_div_of_nonneg_right hη zero_le_two
      _ ≤ η * (1 - δ ^ H) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (by linarith only [half]) hη'

end ProtectiveWithdrawal.Cards
