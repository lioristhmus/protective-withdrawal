module

public import ProtectiveWithdrawal.Cards.Theorems.T_whole_policy
public import ProtectiveWithdrawal.Cards.Theorems.T_discount_policy
public import ProtectiveWithdrawal.Cards.Theorems.T_offer_tools
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k a r : ℕ}

private noncomputable def factor (s : ℕ) : ℝ := 1 - 1 / (2 * (s : ℝ))

private lemma factorBounds {s : ℕ} (hs : 2 ≤ s) : 0 < factor s ∧ factor s ≤ 1 := by
  have h : (1 : ℝ) < 2 * (s : ℝ) := by
    exact_mod_cast (show 1 < 2 * s by omega)
  have hp := zero_lt_one.trans h
  exact ⟨sub_pos.mpr ((div_lt_one hp).mpr h),
    sub_le_self _ (div_nonneg zero_le_one hp.le)⟩

private lemma productPos (s : ℕ) : 0 < ∏ i ∈ Finset.Icc 2 s, factor i :=
  Finset.prod_pos fun _ hi => (factorBounds (Finset.mem_Icc.mp hi).1).1

-- Cost 2r shared among s departments, expressed as a discount loss.
private lemma share (x : ℝ) (s r : ℕ) :
    x * factor s * (4 * (r : ℝ)) =
      x * (4 * (r : ℝ)) - x / s * (2 * (r : ℝ)) := by
  rw [factor, mul_sub, mul_one, sub_mul, ← mul_div_assoc, mul_one,
    div_mul_eq_div_div_swap, show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc (2 : ℝ) 2,
    ← mul_assoc (_ / 2) 2, div_mul_cancel₀ _ two_ne_zero]

private def present (a : ℕ) (A : Finset (PWReader k)) : Finset (Fin a) :=
  Finset.univ.filter fun j => A ∩ PWDept k a j.val ≠ ∅

private lemma memPresent {A : Finset (PWReader k)} {j : Fin a} :
    j ∈ present a A ↔ A ∩ PWDept k a j.val ≠ ∅ := by
  simp [present]

private lemma wholeSubset {A : Finset (PWReader k)} {j : Fin a}
    (hA : PWReport a PWOfferMode.whole A) (hj : j ∈ present a A) :
    PWDept k a j.val ⊆ A :=
  (hA.2 j).resolve_left (memPresent.mp hj)

private lemma noCharge {A S : Finset (PWReader k)} {j : Fin a}
    (hj : j ∉ present a A) (h : S ⊆ A) : PWCharge a S j = 0 := by
  have he := not_not.mp (mt memPresent.mpr hj)
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxS, hxj⟩ := Finset.mem_inter.mp hx
  exact Finset.notMem_empty x (he ▸ Finset.mem_inter.mpr ⟨h hxS, hxj⟩)

private lemma distinct {i j : Fin a} (hne : i ≠ j) :
    Disjoint (PWDept k a i.val) (PWDept k a j.val) := by
  apply Finset.disjoint_left.mpr
  intro x hi hj
  have hu := (Finset.mem_filter.mp hi).2
  have hv := (Finset.mem_filter.mp hj).2
  exact hne (Fin.ext (by omega))

-- A complete withdrawal deletes exactly one present department.
private lemma deletion {A : Finset (PWReader k)}
    (hA : PWReport a PWOfferMode.whole A) (j : Fin a) :
    PWReport a PWOfferMode.whole (A \ PWDept k a j.val) ∧
    PWHides a A (A \ PWDept k a j.val) j ∧
    present a (A \ PWDept k a j.val) = (present a A).erase j := by
  let B := A \ PWDept k a j.val
  have hBA : B ⊆ A := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have hj : B ∩ PWDept k a j.val = ∅ := Finset.sdiff_inter_self _ _
  have hi (i : Fin a) (hne : i ≠ j) : B ∩ PWDept k a i.val = A ∩ PWDept k a i.val := by
    ext x
    simp only [B, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, Finset.disjoint_left.mp (distinct hne) h.2⟩, h.2⟩⟩
  refine ⟨⟨hBA.trans hA.1, ?_⟩, ⟨hBA, ?_⟩, ?_⟩
  · intro i
    by_cases he : i = j
    · subst i
      exact Or.inl hj
    rcases hA.2 i with hx | hx
    · exact Or.inl ((hi i he).trans hx)
    · exact Or.inr (Finset.subset_sdiff.mpr ⟨hx, distinct he⟩)
  · intro x hx
    obtain ⟨hxa, hxb⟩ := Finset.mem_sdiff.mp hx
    exact Classical.byContradiction fun hn => hxb (Finset.mem_sdiff.mpr ⟨hxa, hn⟩)
  · ext i
    rw [Finset.mem_erase, memPresent, memPresent]
    by_cases he : i = j
    · subst i
      simp only [show A \ PWDept k a j.val ∩ PWDept k a j.val = ∅ from hj,
        ne_eq, not_true_eq_false, false_and]
    · rw [hi i he, and_iff_right he]

private lemma omitted {A B : Finset (PWReader k)} {j : Fin a}
    (hB : PWReport a PWOfferMode.whole B) (h : PWHides a A B j) (hne : A ≠ B) :
    j ∈ present a A ∧ B = A \ PWDept k a j.val := by
  obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr fun hs => hne (Finset.Subset.antisymm hs h.1)
  have hj := h.2 hx
  obtain ⟨hxa, hxb⟩ := Finset.mem_sdiff.mp hx
  refine ⟨memPresent.mpr (Finset.nonempty_iff_ne_empty.mp
    ⟨x, Finset.mem_inter.mpr ⟨hxa, hj⟩⟩), ?_⟩
  have he := (hB.2 j).resolve_right fun hs => hxb (hs hj)
  ext y
  rw [Finset.mem_sdiff]
  constructor
  · intro hy
    exact ⟨h.1 hy, fun hyj => Finset.notMem_empty y
      (he ▸ Finset.mem_inter.mpr ⟨hy, hyj⟩)⟩
  · exact fun hy => Classical.byContradiction fun hn => hy.2 (h.2 (Finset.mem_sdiff.mpr ⟨hy.1, hn⟩))

private lemma successNonempty {A : Finset (PWReader k)}
    (hpos : 0 < A.card) (hs : (∑ j, PWCharge a A j) = A.card) :
    (present a A).Nonempty := by
  by_contra hn
  have hz : (∑ j, PWCharge a A j) = 0 :=
    Finset.sum_eq_zero fun j _ => noCharge (fun hj => hn ⟨j, hj⟩) (Finset.Subset.refl _)
  exact hpos.ne' (hs.symm.trans hz)

private noncomputable def cost (q : Finset (PWReader k) → ℝ) (j : Fin a) : ℝ :=
  ∑ S, q S * (PWCharge a S j : ℝ)

private lemma payoff (q : Finset (PWReader k) → ℝ) (r : ℕ) (j : Fin a) :
    (∑ S, q S * (4 * (r : ℝ) - (PWCharge a S j : ℝ))) =
      (∑ S, q S) * (4 * (r : ℝ)) - cost q j := by
  simp only [cost, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

private lemma listed {A S : Finset (PWReader k)} {m : Bool}
    (hm : S ∈ PWLists a m A) : S ⊆ A ∧ PWOfferSuccess a S := by
  classical
  obtain ⟨hs, h⟩ := Finset.mem_filter.mp hm
  refine ⟨Finset.mem_powerset.mp hs, ?_⟩
  split at h
  · exact h.1
  · exact h

-- The discounted costs sum to at least the discounted minimum size.
private lemma largeCost {A : Finset (PWReader k)} {m : Bool}
    {q : Finset (PWReader k) → ℝ}
    (hn : (present a A).Nonempty)
    (hq : ∀ S, 0 ≤ q S) (hl : ∀ S, 0 < q S → S ∈ PWLists a m A)
    (hmin : ∀ S ⊆ A, PWOfferSuccess a S →
      (∑ j, PWCharge a S j) = S.card ∧ 2 * r ≤ S.card) :
    ∃ j ∈ present a A, (∑ S, q S) / (present a A).card * (2 * (r : ℝ)) ≤ cost q j := by
  have hp : ((present a A).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hn).ne'
  apply Finset.exists_le_of_sum_le hn
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hp, Finset.sum_mul]
  unfold cost
  rw [Finset.sum_comm (s := present a A)]
  apply Finset.sum_le_sum
  intro S _
  rw [← Finset.mul_sum]
  rcases (hq S).eq_or_lt with hz | hpos
  · rw [← hz, zero_mul, zero_mul]
  obtain ⟨hs, hsuccess⟩ := listed (hl S hpos)
  obtain ⟨hsum, hcard⟩ := hmin S hs hsuccess
  apply mul_le_mul_of_nonneg_left _ hpos.le
  rw [← Nat.cast_sum]
  have heq : (∑ j ∈ present a A, PWCharge a S j) = ∑ j, PWCharge a S j :=
    Finset.sum_subset (Finset.subset_univ _) fun _ _ hj => noCharge hj hs
  rw [heq, hsum]
  exact_mod_cast hcard

private lemma zeroCost {A : Finset (PWReader k)} {j : Fin a} {m : Bool}
    {q : Finset (PWReader k) → ℝ} (hj : j ∉ present a A)
    (hq : ∀ S, 0 ≤ q S) (hl : ∀ S, 0 < q S → S ∈ PWLists a m A) :
    cost q j = 0 := by
  apply Finset.sum_eq_zero
  intro S _
  rcases (hq S).eq_or_lt with hz | hpos
  · rw [← hz, zero_mul]
  rw [noCharge hj (listed (hl S hpos)).1, Nat.cast_zero, mul_zero]

private lemma necessary (offers : T_offer_tools) (discount : T_discount_policy)
    {mode : PWOfferMode} {m : Bool} {δ : ℝ} {H : ℕ}
    (hk : 1 ≤ k) (ha : 2 ≤ a) (hr : 3 ≤ r) (ho : r % 2 = 1)
    (he : 2 * k + 1 = r * (2 * a + 1)) (hd : 0 < δ) (hd' : δ < 1)
    (legal : ∀ A : Finset (PWReader k), PWReport a PWOfferMode.whole A → PWReport a mode A)
    (possible : PWDelayOK k a r mode m δ H) :
    δ ^ H ≤ ∏ i ∈ Finset.Icc 2 a, factor i := by
  obtain ⟨q, valid, truth⟩ :=
    (discount k a r mode m δ H hk ha hr ho he hd hd').mp possible
  obtain ⟨_, mono, _, charges, dept⟩ := offers k a r hk ha hr ho he
  have success (A : Finset (PWReader k)) (hA : PWReport a PWOfferMode.whole A)
      (hn : (present a A).Nonempty) : PWOfferSuccess a A := by
    obtain ⟨j, hj⟩ := hn
    exact mono _ _ (wholeSubset hA hj) (dept j).2
  have step (A : Finset (PWReader k)) (hA : PWReport a PWOfferMode.whole A)
      (hs : 2 ≤ (present a A).card) :
      ∃ B : Finset (PWReader k), PWReport a PWOfferMode.whole B ∧
        (present a B).card + 1 = (present a A).card ∧
        (∑ S, q B S) ≤ (∑ S, q A S) * factor (present a A).card := by
    have hn := Finset.card_pos.mp (show 0 < (present a A).card by omega)
    obtain ⟨hq, hl, _⟩ := valid A (legal A hA) (success A hA hn)
    obtain ⟨j, hj, hcost⟩ := largeCost (r := r) hn hq hl (by
      intro S hS hgood
      obtain ⟨h1, _, h2⟩ := charges S (hS.trans hA.1)
      exact ⟨h1, h2 hgood⟩)
    let B := A \ PWDept k a j.val
    obtain ⟨hB, hide, hp⟩ := deletion hA j
    have hc : (present a B).card + 1 = (present a A).card := by
      rw [show present a B = _ from hp, Finset.card_erase_add_one hj]
    have hok := success B hB (Finset.card_pos.mp (by omega))
    obtain ⟨hqB, hlB, _⟩ := valid B (legal B hB) hok
    have hjB : j ∉ present a B := hp.symm ▸ Finset.notMem_erase _ _
    have heq := zeroCost hjB hqB hlB
    have ht := truth A B j (legal A hA) (legal B hB) hide hok
    rw [payoff, payoff, heq, sub_zero] at ht
    refine ⟨B, hB, hc, ?_⟩
    have hrp : 0 < 4 * (r : ℝ) := by exact_mod_cast (show 0 < 4 * r by omega)
    apply (mul_le_mul_iff_left₀ hrp).mp
    rw [share]
    exact ht.trans (sub_le_sub_left hcost _)
  have chain (s : ℕ) (A : Finset (PWReader k)) (hA : PWReport a PWOfferMode.whole A)
      (hc : (present a A).card = s) (hs : 1 ≤ s) :
      δ ^ H ≤ (∑ S, q A S) * ∏ i ∈ Finset.Icc 2 s, factor i := by
    induction s generalizing A with
    | zero => omega
    | succ s ih =>
      by_cases h : s = 0
      · subst s
        have hok := success A hA (Finset.card_pos.mp (by omega))
        have hlow := (valid A (legal A hA) hok).2.2.1
        rw [Finset.Icc_eq_empty_of_lt (show (1 : ℕ) < 2 by omega),
          Finset.prod_empty, mul_one]
        exact hlow
      obtain ⟨B, hB, hb, hx⟩ := step A hA (by omega)
      rw [hc] at hx
      refine (ih B hB (by omega) (by omega)).trans ?_
      rw [Finset.prod_Icc_succ_top (by omega), mul_left_comm (∑ S, q A S),
        mul_comm (∏ i ∈ Finset.Icc 2 s, factor i)]
      exact mul_le_mul_of_nonneg_right hx (productPos s).le
  have hA : PWReport a PWOfferMode.whole (PWNames k a) :=
    ⟨Finset.Subset.refl _, fun j => Or.inr (dept j).1⟩
  have hp : present a (PWNames k a) = Finset.univ := by
    ext j
    simp only [memPresent, Finset.mem_univ, iff_true, Finset.inter_eq_right.mpr (dept j).1]
    have hm := (charges _ (dept j).1).2.2 (dept j).2
    exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
  have hc : (present a (PWNames k a)).card = a := by rw [hp, Finset.card_univ, Fintype.card_fin]
  have hok := success _ hA (Finset.card_pos.mp (by omega))
  have hi := (valid _ (legal _ hA) hok).2.2.2
  exact (chain a _ hA hc (by omega)).trans (mul_le_of_le_one_left (productPos a).le hi)

-- The mass when exactly s departments offer all their members.
private noncomputable def level (a s : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc (s + 1) a, factor i

private lemma levelBounds {s : ℕ} (hs : 1 ≤ s) :
    (∏ i ∈ Finset.Icc 2 a, factor i) ≤ level a s ∧ level a s ≤ 1 := by
  constructor
  · apply Finset.prod_le_prod_of_subset_of_le_one₀
    · intro i hi
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, hu⟩
    · exact fun _ hi => (factorBounds (Finset.mem_Icc.mp hi).1).1.le
    · exact fun _ hi _ => (factorBounds (Finset.mem_Icc.mp hi).1).2
  · apply Finset.prod_le_one₀
    · intro i hi
      have h := (Finset.mem_Icc.mp hi).1
      exact (factorBounds (s := i) (by omega)).1.le
    · intro i hi
      have h := (Finset.mem_Icc.mp hi).1
      exact (factorBounds (s := i) (by omega)).2

private lemma levelStep {s t : ℕ} (h : t + 1 = s) (ha : s ≤ a) :
    level a t = level a s * factor s := by
  have he : Finset.Icc (t + 1) a = insert s (Finset.Icc (s + 1) a) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold level
  rw [he, Finset.prod_insert (by simp), mul_comm]

private noncomputable def uniform (k : ℕ) (D : Finset (Fin a))
    (S : Finset (PWReader k)) : ℝ :=
  ∑ i ∈ D, if S = PWDept k a i.val then level a D.card / D.card else 0

private lemma uniformTotal (k : ℕ) {D : Finset (Fin a)} (hn : D.Nonempty) :
    (∑ S, uniform k D S) = level a D.card := by
  have hp : (D.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hn).ne'
  unfold uniform
  rw [Finset.sum_comm]
  simp [nsmul_eq_mul, mul_div_cancel₀ _ hp]

private lemma uniformCost {D : Finset (Fin a)} {j : Fin a} (hj : j ∈ D)
    (hjcard : (PWDept k a j.val).card = 2 * r) :
    cost (uniform k D) j = level a D.card / D.card * (2 * (r : ℝ)) := by
  unfold cost uniform
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single_of_mem j hj]
  · simp only [PWCharge, Finset.inter_self, hjcard, Nat.cast_mul, Nat.cast_ofNat]
  · intro i _ hi
    rw [PWCharge, Finset.disjoint_iff_inter_eq_empty.mp (distinct hi),
      Finset.card_empty, Nat.cast_zero, mul_zero]

private lemma sufficient (offers : T_offer_tools) (discount : T_discount_policy)
    {δ : ℝ} {H : ℕ} (hk : 1 ≤ k) (ha : 2 ≤ a) (hr : 3 ≤ r) (ho : r % 2 = 1)
    (he : 2 * k + 1 = r * (2 * a + 1)) (hd : 0 < δ) (hd' : δ < 1)
    (hbound : δ ^ H ≤ ∏ i ∈ Finset.Icc 2 a, factor i) :
    PWDelayOK k a r PWOfferMode.whole false δ H := by
  classical
  obtain ⟨_, mono, _, charges, dept⟩ := offers k a r hk ha hr ho he
  have nonempty (A : Finset (PWReader k)) (hA : PWReport a PWOfferMode.whole A)
      (hs : PWOfferSuccess a A) : (present a A).Nonempty := by
    obtain ⟨hsum, _, hmin⟩ := charges A hA.1
    exact successNonempty (lt_of_lt_of_le (by omega) (hmin hs)) hsum
  have valid (A : Finset (PWReader k)) (hA : PWReport a PWOfferMode.whole A)
      (hs : PWOfferSuccess a A) :
      (∀ S, 0 ≤ uniform k (present a A) S) ∧
      (∀ S, 0 < uniform k (present a A) S → S ∈ PWLists a false A) ∧
      δ ^ H ≤ (∑ S, uniform k (present a A) S) ∧
      (∑ S, uniform k (present a A) S) ≤ 1 := by
    have hn := nonempty A hA hs
    have hb := levelBounds (a := a) (Finset.card_pos.mpr hn)
    rw [uniformTotal k hn]
    refine ⟨?_, ?_, hbound.trans hb.1, hb.2⟩
    · intro S
      apply Finset.sum_nonneg
      intro i _
      split
      · exact div_nonneg ((productPos a).le.trans hb.1) (Nat.cast_nonneg _)
      · exact le_rfl
    · intro S hp
      by_contra hnlist
      apply hp.ne'
      apply Finset.sum_eq_zero
      intro i hi
      have hne : S ≠ PWDept k a i.val := by
        intro heq
        subst S
        exact hnlist (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (wholeSubset hA hi), (dept i).2⟩)
      exact ite_eq_right hne
  apply (discount k a r PWOfferMode.whole false δ H hk ha hr ho he hd hd').mpr
  refine ⟨fun A => uniform k (present a A), valid, ?_⟩
  intro A B j hA hB hide hs
  by_cases heq : A = B
  · subst B
    exact le_rfl
  have hnA := nonempty A hA (mono B A hide.1 hs)
  have hnB := nonempty B hB hs
  obtain ⟨hj, hdel⟩ := omitted hB hide heq
  have hp : present a B = (present a A).erase j := by rw [hdel, (deletion hA j).2.2]
  have hc : (present a B).card + 1 = (present a A).card := by
    rw [hp, Finset.card_erase_add_one hj]
  have hle : (present a A).card ≤ a := by
    simpa only [Fintype.card_fin] using (present a A).card_le_univ
  have hcard : (PWDept k a j.val).card = 2 * r := by
    obtain ⟨_, upper, lower⟩ := charges _ (dept j).1
    exact le_antisymm (by simpa only [PWCharge, Finset.inter_self] using upper j)
      (lower (dept j).2)
  have hz := zeroCost (j := j) (by rw [hp]; exact Finset.notMem_erase _ _)
    (valid B hB hs).1 (valid B hB hs).2.1
  rw [payoff, payoff, hz, sub_zero, uniformTotal k hnB, uniformTotal k hnA,
    uniformCost hj hcard, levelStep hc hle, share]

/-- Restrict incentive comparisons to whole reports and delete a department
of at least average cost at each step. Conversely distribute the prescribed
mass uniformly over whole departments. Every successful strict omission
leaves its reporting department indifferent. -/
theorem S_whole_policy_v1 (discount : T_discount_policy) (offers : T_offer_tools) :
    T_whole_policy := by
  intro k a r δ H hk ha hr ho he hd hd'
  refine ⟨⟨?_, sufficient offers discount hk ha hr ho he hd hd'⟩, ?_⟩
  · exact fun h => necessary offers discount hk ha hr ho he hd hd' (fun _ hA => hA) h
  · exact fun _ h => necessary offers discount hk ha hr ho he hd hd' (fun _ hA => ⟨hA.1, trivial⟩) h

end ProtectiveWithdrawal.Cards
