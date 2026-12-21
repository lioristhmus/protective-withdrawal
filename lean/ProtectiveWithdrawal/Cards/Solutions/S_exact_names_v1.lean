module

public import ProtectiveWithdrawal.Cards.Theorems.T_exact_names
public import ProtectiveWithdrawal.Cards.Theorems.T_offer_tools
public import ProtectiveWithdrawal.Cards.Theorems.T_outside_count
public import ProtectiveWithdrawal.Cards.Theorems.T_width
public import ProtectiveWithdrawal.Cards.Theorems.T_uniform_trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma listMem {k a : ℕ} {S A : Finset (PWReader k)} :
    S ∈ PWLists a true A ↔ S ⊆ A ∧ PWMinimalList a S := by
  simp [PWLists]

private lemma listMono {k a : ℕ} {A B : Finset (PWReader k)} (h : A ⊆ B) :
    PWLists a true A ⊆ PWLists a true B := by
  intro S hs
  obtain ⟨hS, hmin⟩ := listMem.mp hs
  exact listMem.mpr ⟨hS.trans h, hmin⟩

private lemma listBounds (offers : T_offer_tools) (outside : T_outside_count) (width : T_width)
    {k a r : ℕ} (hk : 1 ≤ k) (ha : 2 ≤ a) (hr : 3 ≤ r) (ho : r % 2 = 1)
    (hn : 2 * k + 1 = r * (2 * a + 1)) :
    let M := (PWLists a true (PWNames k a)).card
    2 ≤ M ∧ M ≤ ∑ j ∈ Finset.Icc 1 (PWWidth r), Nat.choose (2 * r * a) j := by
  obtain ⟨_, _, minimal, charges, dept⟩ := offers k a r hk ha hr ho hn
  have lower (S) (hs : S ∈ PWLists a true (PWNames k a)) : 1 ≤ S.card := by
    obtain ⟨sub, ok, _⟩ := listMem.mp hs
    exact le_trans (by omega : 1 ≤ 2 * r) ((charges S sub).2.2 ok)
  constructor
  · have pick (j : ℕ) (hj : j < a) :
        ∃ S ∈ PWLists a true (PWNames k a), S ⊆ PWDept k a j := by
      obtain ⟨sub, ok⟩ := dept ⟨j, hj⟩
      obtain ⟨S, hs, hm⟩ := minimal _ ok
      exact ⟨S, listMem.mpr ⟨hs.trans sub, hm⟩, hs⟩
    obtain ⟨S, hS, hs⟩ := pick 0 (by omega)
    obtain ⟨T, hT, ht⟩ := pick 1 ha
    refine Finset.one_lt_card.mpr ⟨S, hS, T, hT, ?_⟩
    intro heq
    obtain ⟨e, he⟩ := Finset.card_pos.mp (lower S hS)
    have h0 := (Finset.mem_filter.mp (hs he)).2
    have h1 := (Finset.mem_filter.mp (ht (heq ▸ he))).2
    omega
  · have n : (PWNames k a).card = 2 * r * a := by
      rw [PWNames, Finset.card_compl, Fintype.card_fin, hn, (outside k a r hk ha hr ho hn).1,
        Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel, ← Nat.mul_assoc, Nat.mul_comm r 2]
    let F := fun j => Finset.powersetCard j (PWNames k a)
    have cover : PWLists a true (PWNames k a) ⊆ (Finset.Icc 1 (PWWidth r)).biUnion F := by
      intro S hs
      obtain ⟨sub, hm⟩ := listMem.mp hs
      exact Finset.mem_biUnion.mpr ⟨S.card,
        Finset.mem_Icc.mpr ⟨lower S hs, (width k a r hk ha hr ho hn S hm).1⟩,
        Finset.mem_powersetCard.mpr ⟨sub, rfl⟩⟩
    apply (Finset.card_le_card cover).trans
    simpa only [F, Finset.card_powersetCard, n] using
      (Finset.card_biUnion_le (s := Finset.Icc 1 (PWWidth r)) (t := F))

private lemma leastThreshold {δ η M : ℝ} (hd : 0 < δ) (hd1 : δ < 1)
    (he : 0 < η) (hm : 0 < M) :
    IsLeast {H : ℕ | δ ^ H ≤ η / M} ⌈Real.log (M / η) / Real.log (1 / δ)⌉₊ := by
  have hp : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hd).mpr hd1)
  have threshold (H : ℕ) :
      ⌈Real.log (M / η) / Real.log (1 / δ)⌉₊ ≤ H ↔ δ ^ H ≤ η / M := by
    rw [Nat.ceil_le, div_le_iff₀ hp, ← Real.log_le_log_iff (pow_pos hd H) (div_pos he hm),
      Real.log_pow, ← inv_div η M, Real.log_inv, one_div, Real.log_inv, mul_neg, neg_le_neg_iff]
  exact ⟨(threshold _).mp le_rfl, fun H h => (threshold H).mpr h⟩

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

/-- Two disjoint departments supply distinct successes. Bound all minimal
lists by their cardinality layers, then give each surviving list the same
discounted weight with denominator the full count. -/
theorem S_exact_names_v1 (offers : T_offer_tools) (outside : T_outside_count)
    (width : T_width) (uniform : T_uniform_trace) : T_exact_names := by
  intro k a r hk ha hr hodd hsize N
  obtain ⟨hN, bound⟩ := listBounds offers outside width hk ha hr hodd hsize
  refine ⟨hN, bound, ?_⟩
  intro δ η hδ hδ1 hη hη1
  let M : ℝ := N
  have hM1 : 1 < M := (Nat.one_lt_cast (n := N) (α := ℝ)).mpr hN
  have hM : 0 < M := zero_lt_one.trans hM1
  refine ⟨?_, leastThreshold hδ hδ1 hη hM⟩
  intro H hH
  obtain ⟨_, mono, minimal, charges, _⟩ := offers k a r hk ha hr hodd hsize
  let c := η / M
  let s := fun A : Finset (PWReader k) => ((PWLists a true A).card : ℝ)
  let x := fun A => c * s A
  have count (A : Finset (PWReader k)) (legal : A ⊆ PWNames k a) : s A ≤ M :=
    Nat.cast_le.mpr (Finset.card_le_card (listMono legal))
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
      x A ≤ c * M := mul_le_mul_of_nonneg_left (count A legal) hc
      _ = η := div_mul_cancel₀ _ hM.ne'
  have weight (A : Finset (PWReader k)) (ok : PWOfferSuccess a A) : x A / s A = c :=
    mul_div_cancel_right₀ c (zero_lt_one.trans_le (one A ok)).ne'
  refine uniform k a r false δ η H hk ha hr hodd hsize hδ hδ1 hη.le hd x ?_ ?_ ?_
  · intro A legal ok
    have hx := bounds A legal.1 ok
    exact ⟨hx.1, hx.2.trans hη1⟩
  · intro A B j legalA _ hides okB
    have sub := listMono (a := a) hides.1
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
