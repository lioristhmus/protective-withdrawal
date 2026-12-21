module

public import ProtectiveWithdrawal.Cards.Theorems.T_shrink
public import ProtectiveWithdrawal.Cards.Theorems.T_disc_mass
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k a r H : ℕ} {m : Bool} {δ : ℝ}

private lemma listed {A S : Finset (PWReader k)} (hl : S ∈ PWLists a m A) :
    S ⊆ A ∧ PWOfferSuccess a S := by
  classical
  obtain ⟨hs, h⟩ := Finset.mem_filter.mp hl
  refine ⟨Finset.mem_powerset.mp hs, ?_⟩
  split at h
  · exact h.1
  · exact h

private lemma subreport {U A : Finset (PWReader k)}
    (hu : PWReport a PWOfferMode.single U) (h : A ⊆ U) (b : Bool) :
    PWReport a (some b) A := by
  refine ⟨h.trans hu.1, ?_⟩
  cases b
  · trivial
  · intro j
    exact (Finset.card_le_card (Finset.inter_subset_inter_right h)).trans (hu.2 j)

-- Each available name has a department. On these subreports it is
-- that department's only possible registration.
private lemma owner {e : PWReader k} (he : e ∈ PWNames k a) :
    ∃ j : Fin a, e ∈ PWDept k a j.val := by
  have hn : e.val % (2 * a + 1) ≠ 2 * a := by
    intro h
    exact Finset.mem_compl.mp he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hlt := Nat.mod_lt e.val (show 0 < 2 * a + 1 by omega)
  refine ⟨⟨e.val % (2 * a + 1) / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  dsimp
  omega

private noncomputable def weight (q : Finset (PWReader k) → ℝ) (e : PWReader k) : ℝ :=
  ∑ S, if e ∈ S then q S else 0

-- Every positively weighted list meets C. Summing over its members
-- therefore covers the full discounted mass, even for nonminimal lists.
private lemma largeWeight {C : Finset (PWReader k)} (hc : C.Nonempty)
    (q : Finset (PWReader k) → ℝ) (hn : ∀ S, 0 ≤ q S)
    (hcover : ∀ S, 0 < q S → ∃ e ∈ C, e ∈ S) :
    ∃ e ∈ C, (∑ S, q S) / C.card ≤ weight q e := by
  have hp : (C.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hc).ne'
  apply Finset.exists_le_of_sum_le hc
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hp]
  unfold weight
  rw [Finset.sum_comm (s := C)]
  apply Finset.sum_le_sum
  intro S _
  have hnon (e : PWReader k) (_ : e ∈ C) : (0 : ℝ) ≤ if e ∈ S then q S else 0 := by
    split
    · exact hn S
    · exact le_rfl
  rcases (hn S).eq_or_lt with hz | hpos
  · exact hz.ge.trans (Finset.sum_nonneg hnon)
  obtain ⟨e, he, hs⟩ := hcover S hpos
  simpa only [ite_eq_left hs] using Finset.single_le_sum hnon he

private lemma payoff {A B : Finset (PWReader k)} {j : Fin a} {e : PWReader k}
    (r : ℕ) (hA : PWReport a PWOfferMode.single A) (he : e ∈ A)
    (hj : e ∈ PWDept k a j.val) (hB : B ⊆ A) (p : PWLaw k H)
    (hn : ∀ S, 0 ≤ PWDiscounted δ p S)
    (hl : ∀ S, 0 < PWDiscounted δ p S → S ∈ PWLists a m B) :
    PWUtility a r δ p j =
      (∑ S, PWDiscounted δ p S) * (4 * (r : ℝ)) - weight (PWDiscounted δ p) e := by
  unfold PWUtility weight
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_sub]
  rcases (hn S).eq_or_lt with hz | hpos
  · simp [← hz]
  have hsub := (listed (hl S hpos)).1.trans hB
  have heq : S ∩ PWDept k a j.val = if e ∈ S then {e} else ∅ := by
    ext x
    have hxe (hx : x ∈ S ∩ PWDept k a j.val) : x = e := by
      obtain ⟨hxS, hxj⟩ := Finset.mem_inter.mp hx
      exact Finset.card_le_one_iff.mp (hA.2 j)
        (Finset.mem_inter.mpr ⟨hsub hxS, hxj⟩) (Finset.mem_inter.mpr ⟨he, hj⟩)
    by_cases h : e ∈ S
    · rw [ite_eq_left h, Finset.mem_singleton]
      exact ⟨hxe, fun h' => h'.symm ▸ Finset.mem_inter.mpr ⟨h, hj⟩⟩
    · rw [ite_eq_right h]
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      exact h (hxe hx ▸ (Finset.mem_inter.mp hx).1)
  unfold PWCharge
  rw [heq]
  by_cases h : e ∈ S <;> simp [h]

-- Bernoulli applied to the reciprocal comparison yields a telescoping
-- ratio without taking logarithms or dividing by the mechanism's mass.
private lemma stepPower {x y s : ℝ} {v : ℕ} (hv : 0 < (v : ℝ)) (hs : 0 < s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y * v ≤ x * v - x / s) :
    y ^ v * (2 / s) ≤ x ^ v * (2 / (s + 1)) := by
  have hxy : y ≤ x :=
    le_of_mul_le_mul_right (h.trans (sub_le_self _ (div_nonneg hx hs.le))) hv
  have hc : y * (1 + 1 / s / v) ≤ x := by
    rw [mul_add, mul_one, ← mul_div_assoc, ← mul_div_assoc, mul_one]
    calc
      y + y / s / v ≤ y + x / s / v :=
        add_le_add le_rfl (div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right hxy hs.le) hv.le)
      _ ≤ x := by
        rw [← le_sub_iff_add_le', div_le_iff₀ hv, sub_mul]
        exact le_sub_comm.mp h
  have ht : 0 ≤ 1 / s / (v : ℝ) := div_nonneg (div_nonneg zero_le_one hs.le) hv.le
  have hb := one_add_mul_le_pow ((neg_nonpos.mpr zero_le_two).trans ht) v
  rw [mul_div_cancel₀ _ hv.ne'] at hb
  have hpow : y ^ v * (1 + 1 / s) ≤ x ^ v := by
    apply (mul_le_mul_of_nonneg_left hb (pow_nonneg hy v)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hy (add_nonneg zero_le_one ht)) hc v
  have hs1 := add_pos hs zero_lt_one
  have heq : (1 + 1 / s) * (2 / (s + 1)) = 2 / s := by
    rw [show 1 + 1 / s = (s + 1) / s by rw [add_div, div_self hs.ne'],
      div_mul_eq_mul_div, mul_div_cancel₀ _ hs1.ne']
  rw [← heq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow (div_nonneg zero_le_two hs1.le)

-- In the deleted report, every supported list omits the chosen name.
private lemma removeWeight {A : Finset (PWReader k)} {e : PWReader k}
    {q : Finset (PWReader k) → ℝ}
    (hn : ∀ S, 0 ≤ q S) (hl : ∀ S, 0 < q S → S ∈ PWLists a m (A.erase e)) :
    weight q e = 0 := by
  apply Finset.sum_eq_zero
  intro S _
  rcases (hn S).eq_or_lt with hz | hpos
  · simp [← hz]
  exact ite_eq_right fun h => Finset.notMem_erase e A ((listed (hl S hpos)).1 h)

-- Recover truthfulness for the single omitted department. The domain of
-- the mechanism may allow larger reports than the ones used here.
private lemma removeStep {b : Bool} {μ : PWMechanism k H} {A : Finset (PWReader k)}
    {e : PWReader k} {s : ℝ} (hr : 3 ≤ r) (hs : 0 < s)
    (truth : PWTruthful a r (some b) δ μ) (one : PWReport a PWOfferMode.single A)
    (he : e ∈ A)
    (hn : ∀ S, 0 ≤ PWDiscounted δ (μ A) S)
    (hl : ∀ S, 0 < PWDiscounted δ (μ A) S → S ∈ PWLists a m A)
    (hn' : ∀ S, 0 ≤ PWDiscounted δ (μ (A.erase e)) S)
    (hl' : ∀ S, 0 < PWDiscounted δ (μ (A.erase e)) S → S ∈ PWLists a m (A.erase e))
    (hweight : (∑ S, PWDiscounted δ (μ A) S) / s ≤ weight (PWDiscounted δ (μ A)) e) :
    (∑ S, PWDiscounted δ (μ (A.erase e)) S) ^ (4 * r) * (2 / s) ≤
      (∑ S, PWDiscounted δ (μ A) S) ^ (4 * r) * (2 / (s + 1)) := by
  obtain ⟨j, hj⟩ := owner (one.1 he)
  have hh : PWHides a A (A.erase e) j := by
    refine ⟨Finset.erase_subset _ _, ?_⟩
    intro f hf
    obtain ⟨hfA, hfB⟩ := Finset.mem_sdiff.mp hf
    have eq : f = e := by
      by_contra h
      exact hfB (Finset.mem_erase.mpr ⟨h, hfA⟩)
    exact eq.symm ▸ hj
  have h := truth A (A.erase e) j (subreport one (Finset.Subset.refl _) b)
    (subreport one hh.1 b) hh
  rw [payoff r one he hj hh.1 _ hn' hl', removeWeight hn' hl', sub_zero,
    payoff r one he hj (Finset.Subset.refl _) _ hn hl] at h
  have hv : 0 < ((4 * r : ℕ) : ℝ) := by exact_mod_cast (show 0 < 4 * r by omega)
  apply stepPower hv hs (Finset.sum_nonneg fun S _ => hn S) (Finset.sum_nonneg fun S _ => hn' S)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact h.trans (sub_le_sub_left hweight _)

private noncomputable def factor (A C : Finset (PWReader k)) : ℝ :=
  2 / (((A ∩ C).card : ℝ) + 1)

-- The factor for i changes from 2/(s+1) to 2/s, all others stay fixed.
private lemma productStep {n v : ℕ} {G : Fin n → Finset (PWReader k)}
    {A : Finset (PWReader k)} {e : PWReader k} {i : Fin n} {x y : ℝ}
    (he : e ∈ A ∩ G i) (same : ∀ j, j ≠ i → A.erase e ∩ G j = A ∩ G j)
    (h : y ^ v * (2 / ((A ∩ G i).card : ℝ)) ≤
      x ^ v * (2 / (((A ∩ G i).card : ℝ) + 1))) :
    y ^ v * (∏ j, factor (A.erase e) (G j)) ≤ x ^ v * (∏ j, factor A (G j)) := by
  have hi : factor (A.erase e) (G i) = 2 / ((A ∩ G i).card : ℝ) := by
    rw [factor, Finset.erase_inter, ← Nat.cast_add_one, Finset.card_erase_add_one he]
  have rest : (∏ j ∈ Finset.univ.erase i, factor (A.erase e) (G j)) =
      ∏ j ∈ Finset.univ.erase i, factor A (G j) := by
    apply Finset.prod_congr rfl
    intro j hj
    unfold factor
    rw [same j (Finset.mem_erase.mp hj).1]
  rw [← Finset.mul_prod_erase _ (fun j => factor (A.erase e) (G j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => factor A (G j)) (Finset.mem_univ i),
    hi, rest, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right h
  exact Finset.prod_nonneg fun _ _ => div_nonneg zero_le_two (add_nonneg (Nat.cast_nonneg _) zero_le_one)

/-- Delete a name of at least average discounted weight from a nonsingleton
group. Strong induction on the report telescopes the one-step estimates. -/
theorem S_shrink_v1 (mass : T_disc_mass) : T_shrink := by
  intro k a r _ _ hr _ _ δ hδ hδ' b m H μ mech G disj single test A
  have valid (B : Finset (PWReader k)) (sub : B ⊆ Finset.univ.biUnion G)
      (success : PWOfferSuccess a B) :=
    (mass k a H m δ hδ hδ' B success).1 _ (mech.1 B (subreport single sub b))
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro sub success
    obtain ⟨hn, hl, lo, _⟩ := valid A sub success
    have meet := (test A sub).mp success
    by_cases big : ∃ i, 1 < (A ∩ G i).card
    · obtain ⟨i, hi⟩ := big
      have cover (S : Finset (PWReader k)) (h : 0 < PWDiscounted δ (μ A) S) :
          ∃ e ∈ A ∩ G i, e ∈ S := by
        obtain ⟨hs, hs'⟩ := listed (hl S h)
        obtain ⟨e, he⟩ := (test S (hs.trans sub)).mp hs' i
        obtain ⟨heS, heG⟩ := Finset.mem_inter.mp he
        exact ⟨e, Finset.mem_inter.mpr ⟨hs heS, heG⟩, heS⟩
      obtain ⟨e, he, hw⟩ := largeWeight (meet i) _ hn cover
      obtain ⟨heA, heG⟩ := Finset.mem_inter.mp he
      have same (j) (hne : j ≠ i) : A.erase e ∩ G j = A ∩ G j := by
        rw [Finset.erase_inter]
        exact Finset.erase_eq_of_notMem fun h =>
          Finset.disjoint_left.mp (disj i j hne.symm) heG (Finset.mem_inter.mp h).2
      have sub' := (Finset.erase_subset e A).trans sub
      have success' : PWOfferSuccess a (A.erase e) := by
        apply (test _ sub').mpr
        intro j
        by_cases hj : j = i
        · subst j
          rw [Finset.erase_inter, ← Finset.card_pos, Finset.card_erase_of_mem he]
          omega
        · rw [same j hj]
          exact meet j
      obtain ⟨hn', hl', _⟩ := valid _ sub' success'
      have hs : (0 : ℝ) < (A ∩ G i).card := by exact_mod_cast (Finset.card_pos.mpr (meet i))
      have step := removeStep hr hs mech.2 (subreport single sub true) heA hn hl hn' hl' hw
      exact (ih _ (Finset.erase_ssubset heA) sub' success').trans (productStep he same step)
    · have allOne (i) : (A ∩ G i).card = 1 :=
        le_antisymm (le_of_not_gt fun h => big ⟨i, h⟩) (Finset.card_pos.mpr (meet i))
      have prod : (∏ i, (2 : ℝ) / (((A ∩ G i).card : ℝ) + 1)) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        rw [allOne, Nat.cast_one, one_add_one_eq_two, div_self two_ne_zero]
      rw [prod, mul_one]
      exact pow_le_pow_left₀ (pow_nonneg hδ.le H) lo _

end ProtectiveWithdrawal.Cards
