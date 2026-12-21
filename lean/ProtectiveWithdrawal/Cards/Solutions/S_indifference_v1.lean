module

public import ProtectiveWithdrawal.Cards.Theorems.T_indifference
public import ProtectiveWithdrawal.Cards.Theorems.T_offer_tools
public import ProtectiveWithdrawal.Cards.Theorems.T_disc_mass
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k r H : ℕ} {δ : ℝ}

private abbrev dept (k : ℕ) (j : Fin 2) := PWDept k 2 j.val

private def other (j : Fin 2) : Fin 2 := ⟨1 - j.val, by omega⟩

private lemma otherNe (j : Fin 2) : other j ≠ j := by
  intro h
  have e : 1 - j.val = j.val := congrArg Fin.val h
  omega

private lemma disjointDept {i j : Fin 2} (hne : i ≠ j) :
    Disjoint (dept k i) (dept k j) := by
  apply Finset.disjoint_left.mpr
  intro x hi hj
  have hu := (Finset.mem_filter.mp hi).2
  have hv := (Finset.mem_filter.mp hj).2
  exact hne (Fin.ext (by omega))

private lemma withoutDept (k : ℕ) (j : Fin 2) :
    PWNames k 2 \ dept k j = dept k (other j) := by
  have hj : j = 0 ∨ j = 1 := by omega
  ext x
  rcases hj with rfl | rfl
  · change x ∈ PWNames k 2 \ PWDept k 2 0 ↔ x ∈ PWDept k 2 1
    simp only [PWNames, PWOutside, PWDept, Finset.mem_sdiff, Finset.mem_compl,
      Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · change x ∈ PWNames k 2 \ PWDept k 2 1 ↔ x ∈ PWDept k 2 0
    simp only [PWNames, PWOutside, PWDept, Finset.mem_sdiff, Finset.mem_compl,
      Finset.mem_filter, Finset.mem_univ, true_and]
    omega

private lemma singleLegal (j : Fin 2) (sub : dept k j ⊆ PWNames k 2) :
    PWReport 2 PWOfferMode.whole (dept k j) := by
  refine ⟨sub, ?_⟩
  intro i
  by_cases he : j = i
  · subst i
    exact Or.inr (Finset.Subset.refl _)
  exact Or.inl (Finset.disjoint_iff_inter_eq_empty.mp (disjointDept he))

private lemma hidesAll (k : ℕ) (j : Fin 2) :
    PWHides 2 (PWNames k 2) (PWNames k 2 \ dept k j) j := by
  refine ⟨Finset.sdiff_subset, ?_⟩
  intro x hx
  obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hx
  exact Classical.byContradiction fun he => hn (Finset.mem_sdiff.mpr ⟨h, he⟩)

private lemma listed {A S : Finset (PWReader k)} {m : Bool}
    (hm : S ∈ PWLists 2 m A) : S ⊆ A ∧ PWOfferSuccess 2 S := by
  classical
  obtain ⟨hs, h⟩ := Finset.mem_filter.mp hm
  refine ⟨Finset.mem_powerset.mp hs, ?_⟩
  split at h
  · exact h.1
  · exact h

-- This uses the actual discounted mass of the joint lottery.
private lemma noCost {m : Bool} {p : PWLaw k H} (j : Fin 2)
    (hq : ∀ S, 0 ≤ PWDiscounted δ p S)
    (hl : ∀ S, 0 < PWDiscounted δ p S → S ∈ PWLists 2 m (PWNames k 2 \ dept k j)) :
    PWUtility 2 r δ p j = (∑ S, PWDiscounted δ p S) * (4 * (r : ℝ)) := by
  rw [PWUtility, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rcases (hq S).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  have hd := (Finset.subset_sdiff.mp (listed (hl S hp)).1).2
  rw [PWCharge, Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty,
    Nat.cast_zero, sub_zero]

private lemma aggregate {m : Bool} {p : PWLaw k H}
    (hq : ∀ S, 0 ≤ PWDiscounted δ p S)
    (hl : ∀ S, 0 < PWDiscounted δ p S → S ∈ PWLists 2 m (PWNames k 2))
    (hu : (∑ S, PWDiscounted δ p S) ≤ 1)
    (hmin : ∀ S ⊆ PWNames k 2, PWOfferSuccess 2 S →
      2 * r ≤ PWCharge 2 S 0 + PWCharge 2 S 1) :
    PWUtility 2 r δ p 0 + PWUtility 2 r δ p 1 ≤ 3 * (4 * (r : ℝ)) / 2 := by
  let c := 3 * (4 * (r : ℝ)) / 2
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by norm_num)
  apply le_trans _ (mul_le_of_le_one_left hc hu)
  rw [PWUtility, PWUtility, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro S _
  rw [← mul_add]
  rcases (hq S).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ hp.le
  obtain ⟨hs, hg⟩ := listed (hl S hp)
  have h : 2 * (r : ℝ) ≤ (PWCharge 2 S 0 : ℝ) + (PWCharge 2 S 1 : ℝ) := by
    exact_mod_cast hmin S hs hg
  unfold c
  linarith only [h]

private lemma squeezePay (u w : Fin 2 → ℝ) (v : ℝ)
    (bound : u 0 + u 1 ≤ 3 * v / 2)
    (h : ∀ j, 3 * v / 4 ≤ w j ∧ w j ≤ u j) :
    ∀ j, w j = 3 * v / 4 ∧ u j = 3 * v / 4 := by
  obtain ⟨h₀, g₀⟩ := h 0
  obtain ⟨h₁, g₁⟩ := h 1
  intro j
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> constructor <;> linarith only [bound, h₀, h₁, g₀, g₁]

-- Four possible whole offers, classified relative to the withdrawing department.
private lemma splitWhole {A : Finset (PWReader k)} (hA : PWReport 2 PWOfferMode.whole A)
    (j : Fin 2) :
    A = ∅ ∨ A = dept k j ∨ A = dept k (other j) ∨ A = PWNames k 2 := by
  have cover (x : PWReader k) (hx : x ∈ PWNames k 2) :
      x ∈ dept k j ∨ x ∈ dept k (other j) := by
    rw [← withoutDept, Finset.mem_sdiff]
    by_cases h : x ∈ dept k j
    · exact Or.inl h
    exact Or.inr ⟨hx, h⟩
  have avoid (i : Fin 2) (e : A ∩ dept k i = ∅) :
      ∀ x ∈ A, x ∉ dept k i := by
    intro x hx hi
    exact Finset.notMem_empty x (e ▸ Finset.mem_inter.mpr ⟨hx, hi⟩)
  rcases hA.2 j with h | h <;> rcases hA.2 (other j) with g | g
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun x hx => (cover x (hA.1 hx)).elim (avoid _ h x hx) (avoid _ g x hx)
  · exact Or.inr (Or.inr (Or.inl (Finset.Subset.antisymm
      (fun x hx => (cover x (hA.1 hx)).resolve_left (avoid j h x hx)) g)))
  · exact Or.inr (Or.inl (Finset.Subset.antisymm
      (fun x hx => (cover x (hA.1 hx)).resolve_right (avoid _ g x hx)) h))
  · exact Or.inr (Or.inr (Or.inr (Finset.Subset.antisymm hA.1
      (fun x hx => (cover x hx).elim (fun he => h he) (fun he => g he)))))

private lemma strictHide {A B : Finset (PWReader k)} {j : Fin 2}
    (hA : PWReport 2 PWOfferMode.whole A) (hB : PWReport 2 PWOfferMode.whole B)
    (hide : PWHides 2 A B j) (ne : A ≠ B) :
    (A = dept k j ∧ B = ∅) ∨ (A = PWNames k 2 ∧ B = PWNames k 2 \ dept k j) := by
  obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr fun hs => ne (Finset.Subset.antisymm hs hide.1)
  have hj : x ∈ dept k j := hide.2 hx
  obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hx
  have he := (hB.2 j).resolve_right fun hs => hb (hs hj)
  have eq : B = A \ dept k j := by
    ext y
    rw [Finset.mem_sdiff]
    constructor
    · intro hy
      exact ⟨hide.1 hy, fun hyj => Finset.notMem_empty y
        (he ▸ Finset.mem_inter.mpr ⟨hy, hyj⟩)⟩
    · exact fun hy => Classical.byContradiction fun hn =>
        hy.2 (hide.2 (Finset.mem_sdiff.mpr ⟨hy.1, hn⟩))
  rcases splitWhole hA j with e | e | e | e
  · exact (Finset.notMem_empty x (e ▸ ha)).elim
  · exact Or.inl ⟨e, by rw [eq, e, Finset.sdiff_self]⟩
  · exact (Finset.disjoint_left.mp (disjointDept (otherNe j)) (e ▸ ha) hj).elim
  · exact Or.inr ⟨e, by rw [eq, e]⟩

private noncomputable def coin (k H : ℕ) : PWLaw k H := fun S t =>
  if t = 0 then (if S = dept k 0 then 1 / 2 else 0) +
    (if S = dept k 1 then 1 / 2 else 0) else 0

private noncomputable def sole (H : ℕ) (A : Finset (PWReader k)) : PWLaw k H := fun S t =>
  if t = Fin.last H then (if S = A then 1 else 0) else 0

private noncomputable def rule (k H : ℕ) : PWMechanism k H := fun A =>
  if A = ∅ then (fun _ _ => 0) else if A = PWNames k 2 then coin k H else sole H A

private lemma coinOK (success : PWOfferSuccess 2 (PWNames k 2))
    (good : ∀ j, dept k j ⊆ PWNames k 2 ∧ PWOfferSuccess 2 (dept k j)) :
    PWLawOK 2 false (PWNames k 2) (coin k H) := by
  classical
  refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun hn => (hn success).elim⟩
  · intro S t
    unfold coin
    split
    · apply add_nonneg <;> split <;> norm_num
    exact le_rfl
  · norm_num [coin, Finset.sum_add_distrib]
  · intro S t hp
    have mem (j : Fin 2) : dept k j ∈ PWLists 2 false (PWNames k 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (good j).1, (good j).2⟩
    by_cases he : S = dept k 0
    · exact he.symm ▸ mem 0
    by_cases hf : S = dept k 1
    · exact hf.symm ▸ mem 1
    simp [coin, he, hf] at hp

private lemma soleOK {A : Finset (PWReader k)} (hg : PWOfferSuccess 2 A) :
    PWLawOK 2 false A (sole H A) := by
  classical
  refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun hn => (hn hg).elim⟩
  · intro S t
    unfold sole
    split
    · split <;> norm_num
    exact le_rfl
  · simp [sole]
  · intro S t hp
    by_cases he : S = A
    · subst S
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hg⟩
    simp [sole, he] at hp

private lemma coinPay (j : Fin 2) (card : ∀ i, (dept k i).card = 2 * r) :
    PWUtility 2 r δ (coin k H) j = 3 * (4 * (r : ℝ)) / 4 := by
  have charge (i : Fin 2) : PWCharge 2 (dept k i) j = if i = j then 2 * r else 0 := by
    by_cases he : i = j
    · subst i
      rw [ite_eq_left rfl, PWCharge, Finset.inter_self, card]
    · rw [ite_eq_right he, PWCharge, Finset.disjoint_iff_inter_eq_empty.mp (disjointDept he),
        Finset.card_empty]
  have hj : j = 0 ∨ j = 1 := by omega
  simp [PWUtility, PWDiscounted, coin, ite_mul, add_mul, Finset.sum_add_distrib, charge]
  rcases hj with rfl | rfl <;> norm_num <;> ring

private lemma solePay (A : Finset (PWReader k)) (j : Fin 2) :
    PWUtility 2 r δ (sole H A) j = δ ^ H * (4 * (r : ℝ) - (PWCharge 2 A j : ℝ)) := by
  simp [PWUtility, PWDiscounted, sole, ite_mul]

/-- Compare the two truthful utilities with the two withdrawal utilities
using actual discounted masses. For attainment classify whole offers and
check the joint law and each strict omission separately. -/
theorem S_indifference_v1 (offers : T_offer_tools) (mass : T_disc_mass) :
    T_indifference := by
  intro k r δ H hk hr ho he hd hd' v F B
  obtain ⟨_, mono, _, charges, good⟩ := offers k 2 r hk le_rfl hr ho he
  have okF : PWOfferSuccess 2 F := mono _ _ (good 0).1 (good 0).2
  have legalF : PWReport 2 PWOfferMode.whole F :=
    ⟨Finset.Subset.refl _, fun i => Or.inr (good i).1⟩
  have card (i : Fin 2) : (dept k i).card = 2 * r := by
    obtain ⟨_, upper, lower⟩ := charges _ (good i).1
    exact le_antisymm (by simpa only [PWCharge, Finset.inter_self] using upper i)
      (lower (good i).2)
  have vp : 0 ≤ v := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  constructor
  · intro mode m μ hm hμ
    have legal (A : Finset (PWReader k)) (ha : PWReport 2 PWOfferMode.whole A) :
        PWReport 2 mode A := by
      rcases hm with e | e
      · exact e.symm ▸ ha
      · rw [e]
        exact ⟨ha.1, trivial⟩
    have lf := legal F legalF
    obtain ⟨hq, hl, _, hu⟩ := (mass k 2 H m δ hd hd' F okF).1 _ (hμ.1 F lf)
    have total := aggregate (r := r) hq hl hu (by
      intro S hs hg
      obtain ⟨eq, _, lower⟩ := charges S hs
      rw [Fin.sum_univ_two] at eq
      exact (lower hg).trans_eq eq.symm)
    have lb (j : Fin 2) : PWReport 2 mode (B j) ∧ PWOfferSuccess 2 (B j) := by
      change PWReport 2 mode (PWNames k 2 \ dept k j) ∧ PWOfferSuccess 2 (PWNames k 2 \ dept k j)
      rw [withoutDept]
      exact ⟨legal _ (singleLegal _ (good (other j)).1), (good (other j)).2⟩
    have withdraw (j : Fin 2) :
        PWUtility 2 r δ (μ (B j)) j = (∑ S, PWDiscounted δ (μ (B j)) S) * v ∧
        δ ^ H ≤ ∑ S, PWDiscounted δ (μ (B j)) S := by
      obtain ⟨hn, hs, hlo, _⟩ := (mass k 2 H m δ hd hd' _ (lb j).2).1 _ (hμ.1 _ (lb j).1)
      exact ⟨noCost j hn hs, hlo⟩
    have truthful (j : Fin 2) : PWUtility 2 r δ (μ (B j)) j ≤ PWUtility 2 r δ (μ F) j :=
      hμ.2 _ _ j lf (lb j).1 (hidesAll k j)
    refine ⟨total, fun j => ⟨?_, truthful j⟩, ?_⟩
    · rw [(withdraw j).1]
      exact mul_le_mul_of_nonneg_right (withdraw j).2 vp
    · intro floor
      apply squeezePay (fun j => PWUtility 2 r δ (μ F) j)
        (fun j => PWUtility 2 r δ (μ (B j)) j) v total
      intro j
      refine ⟨?_, truthful j⟩
      have low : 3 / 4 ≤ ∑ S, PWDiscounted δ (μ (B j)) S := by
        rcases floor with eq | bd
        · exact eq.ge.trans (withdraw j).2
        exact bd _ (lb j).1 (lb j).2
      rw [(withdraw j).1, show 3 * v / 4 = 3 / 4 * v by ring]
      exact mul_le_mul_of_nonneg_right low vp
  · intro deadline
    have no : ¬ PWOfferSuccess 2 (∅ : Finset (PWReader k)) := by
      intro h
      have lo := (charges _ (Finset.empty_subset _)).2.2 h
      rw [Finset.card_empty] at lo
      omega
    have nonempty (A : Finset (PWReader k)) (h : PWOfferSuccess 2 A) : A ≠ ∅ :=
      fun e => no (e ▸ h)
    have diff (i : Fin 2) : dept k i ≠ F := by
      intro e
      have hx : (dept k (other i)).Nonempty := Finset.card_pos.mp (by rw [card]; omega)
      obtain ⟨x, h⟩ := hx
      have hf : x ∈ F := (good (other i)).1 h
      exact Finset.disjoint_left.mp (disjointDept (otherNe i)) h (e.symm ▸ hf)
    let μ := rule k H
    have noneLaw : μ ∅ = (fun _ _ => 0) := ite_eq_left rfl
    have fullLaw : μ F = coin k H := by
      change rule k H F = _
      rw [rule, ite_eq_right (nonempty F okF), ite_eq_left (show F = PWNames k 2 from rfl)]
    have oneLaw (i : Fin 2) : μ (dept k i) = sole H (dept k i) := by
      change rule k H (dept k i) = _
      rw [rule, ite_eq_right (nonempty _ (good i).2), ite_eq_right (diff i)]
    have fullPay (j : Fin 2) : PWUtility 2 r δ (μ F) j = 3 * v / 4 := by
      rw [fullLaw, coinPay j card]
    have hiddenPay (j : Fin 2) : PWUtility 2 r δ (μ (B j)) j = δ ^ H * v := by
      change PWUtility 2 r δ (μ (PWNames k 2 \ dept k j)) j = _
      rw [withoutDept, oneLaw, solePay, PWCharge,
        Finset.disjoint_iff_inter_eq_empty.mp (disjointDept (otherNe j)),
        Finset.card_empty, Nat.cast_zero, sub_zero]
    have positive (j : Fin 2) : 0 < PWUtility 2 r δ (μ (dept k j)) j := by
      rw [oneLaw, solePay, PWCharge, Finset.inter_self, card, Nat.cast_mul, Nat.cast_ofNat]
      apply mul_pos (pow_pos hd _)
      have rp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      linarith only [rp]
    refine ⟨μ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro A ha
      have single (i : Fin 2) : PWLawOK 2 false (dept k i) (μ (dept k i)) := by
        rw [oneLaw]
        exact soleOK (good i).2
      rcases splitWhole ha 0 with e | e | e | e
      · rw [e, noneLaw]
        exact ⟨fun h => (no h).elim, fun _ _ _ => rfl⟩
      · rw [e]
        exact single 0
      · rw [e]
        exact single (other 0)
      · rw [e, fullLaw]
        exact coinOK okF good
    · intro A C j ha hc hide
      by_cases e : A = C
      · rw [e]
      rcases strictHide ha hc hide e with ⟨ea, ec⟩ | ⟨ea, ec⟩
      · rw [ea, ec, noneLaw]
        simpa [PWUtility, PWDiscounted] using (positive j).le
      · rw [ea, ec, hiddenPay, fullPay]
        exact (mul_le_mul_of_nonneg_right deadline vp).trans_eq (by ring)
    · rw [fullLaw]
      exact fun _ _ => rfl
    · rw [noneLaw]
      exact fun _ _ => rfl
    · intro j
      refine ⟨card j, ?_, fullPay j, hiddenPay j, positive j⟩
      rw [oneLaw]
      exact fun _ _ => rfl

end ProtectiveWithdrawal.Cards
