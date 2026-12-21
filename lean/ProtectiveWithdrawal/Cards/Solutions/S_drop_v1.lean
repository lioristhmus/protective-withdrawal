module

public import ProtectiveWithdrawal.Cards.Theorems.T_drop
public import ProtectiveWithdrawal.Cards.Theorems.T_disc_mass
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k a r H : ℕ} {m : Bool} {δ η : ℝ}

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

-- A supported list meets every group. A second representative would
-- permit the deletion of the first without losing feasibility.
private lemma uniqueHit {G : Fin (PWWidth r) → Finset (PWReader k)}
    {A S : Finset (PWReader k)} (disj : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (test : ∀ B : Finset (PWReader k), B ⊆ Finset.univ.biUnion G →
      (PWOfferSuccess a B ↔ ∀ i, (B ∩ G i).Nonempty))
    (sub : A ⊆ Finset.univ.biUnion G) (i : Fin (PWWidth r)) (hl : S ∈ PWLists a true A) :
    ∃ e ∈ A ∩ G i, e ∈ S ∧ ∀ f ∈ A ∩ G i, f ∈ S → f = e := by
  classical
  obtain ⟨hs, hmin⟩ := Finset.mem_filter.mp hl
  have sa := Finset.mem_powerset.mp hs
  have hm : PWMinimalList a S := by simpa using hmin
  have hits := (test _ (sa.trans sub)).mp hm.1
  obtain ⟨e, he⟩ := hits i
  obtain ⟨heS, heG⟩ := Finset.mem_inter.mp he
  refine ⟨e, Finset.mem_inter.mpr ⟨sa heS, heG⟩, heS, ?_⟩
  intro f hf hfS
  by_contra hne
  apply hm.2 e heS
  apply (test _ ((Finset.erase_subset e S).trans (sa.trans sub))).mpr
  intro j
  by_cases hji : j = i
  · subst j
    exact ⟨f, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hfS⟩, (Finset.mem_inter.mp hf).2⟩⟩
  · rw [Finset.erase_inter, Finset.erase_eq_of_notMem (fun h =>
      Finset.disjoint_left.mp (disj i j (Ne.symm hji)) heG (Finset.mem_inter.mp h).2)]
    exact hits j

private lemma sumWeight {J : Finset (PWReader k)} {q : Finset (PWReader k) → ℝ}
    (hn : ∀ S, 0 ≤ q S)
    (h : ∀ S, 0 < q S → ∃ e ∈ J, e ∈ S ∧ ∀ f ∈ J, f ∈ S → f = e) :
    (∑ e ∈ J, weight q e) = ∑ S, q S := by
  unfold weight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rcases (hn S).eq_or_lt with hz | hp
  · simp [← hz]
  obtain ⟨e, he, heS, unique⟩ := h S hp
  rw [Finset.sum_eq_single_of_mem e he, ite_eq_left heS]
  intro f hf hne
  exact ite_eq_right fun hfs => hne (unique f hf hfs)

private lemma absentEq (p : PWLaw k H) (e : PWReader k) (total : (∑ S, ∑ t, p S t) = 1) :
    PWAbsent p e = 1 - weight (fun S => ∑ t, p S t) e := by
  rw [eq_sub_iff_add_eq, PWAbsent, weight, ← Finset.sum_add_distrib, ← total]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : e ∈ S <;> simp [h]

private lemma absentDiscount (δ : ℝ) (p : PWLaw k H) (e : PWReader k) :
    (∑ S, PWDiscounted δ p S) - weight (PWDiscounted δ p) e =
    ∑ S, ∑ t, (if e ∉ S then p S t else 0) * δ ^ t.val := by
  rw [weight, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : e ∈ S <;> simp [PWDiscounted, h]

-- Multiplication by the discount keeps the contribution of a positive
-- difference below that difference and the other contributions nonpositive.
private lemma compareAtom (P : Prop) [Decidable P] (a u b d : ℝ)
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    let E := decide (u * b < if P then a else 0)
    (if P then a else 0) * d - u * (b * d) ≤
      (if P ∧ E then a else 0) - u * (if E then b else 0) := by
  intro E
  rw [← mul_assoc, ← sub_mul]
  by_cases h : u * b < if P then a else 0
  · have hE : E = true := decide_eq_true h
    simpa [hE] using
      (mul_le_of_le_one_right (sub_nonneg.mpr h.le) hd')
  · have hE : E = false := decide_eq_false h
    simp only [hE, Bool.false_eq_true, and_false, ite_false, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) hd

private lemma discountBounds {b : Bool} {μ : PWMechanism k H}
    {A : Finset (PWReader k)} {e : PWReader k}
    (hδ : 0 < δ) (hδ' : δ < 1) (erase : PWErases a (some b) η μ)
    (legal : PWReport a (some b) A) (success : PWOfferSuccess a A) (he : e ∈ A)
    (hn : ∀ S t, 0 ≤ μ A S t) :
    let u := PWAbsent (μ A) e
    let w := (∑ S, PWDiscounted δ (μ A) S) - weight (PWDiscounted δ (μ A)) e
    0 ≤ u ∧ u * δ ^ H ≤ w ∧
      w ≤ u * (∑ S, PWDiscounted δ (μ (A.erase e)) S) + u * η := by
  intro u w
  have nn (S t) : 0 ≤ if e ∉ S then μ A S t else 0 := by
    split
    · exact hn S t
    · exact le_rfl
  have hu : 0 ≤ u := Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun t _ => nn S t
  unfold w
  rw [absentDiscount]
  refine ⟨hu, ?_, ?_⟩
  · unfold u PWAbsent
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ.le hδ'.le (Nat.le_of_lt_succ t.isLt))
        (nn S t)
  rcases hu.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul, zero_mul, add_zero]
    refine le_trans ?_ hzero.ge
    exact Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun t _ =>
      mul_le_of_le_one_right (nn S t) (pow_le_one₀ hδ.le hδ'.le)
  let E (S : Finset (PWReader k)) (t : Fin (H + 1)) :=
    decide (u * μ (A.erase e) S t < if e ∉ S then μ A S t else 0)
  have tv := le_trans (le_abs_self _) (erase A legal success e he hpos E)
  rw [← sub_le_iff_le_add']
  apply le_trans _ tv
  simp only [PWDiscounted, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun t _ =>
    compareAtom (e ∉ S) (μ A S t) u (μ (A.erase e) S t) (δ ^ t.val)
      (pow_nonneg hδ.le _) (pow_le_one₀ hδ.le hδ'.le)

-- Cancel the terms involving the discount after deletion by combining
-- truthfulness and the bound on the joint law before the summation.
private lemma localBound {v x y z p : ℝ} (hv : 0 < v) (hu : 0 ≤ 1 - p)
    (hc : y * v ≤ x * v - z) (ht : x - z ≤ (1 - p) * y + (1 - p) * η) :
    z - p * z ≤ (z - p * x + (1 - p) * η) * v := by
  linarith only [mul_le_mul_of_nonneg_left hc hu, mul_le_mul_of_nonneg_right ht hv.le]

private lemma bestName (J : Finset (PWReader k)) (hJ : J.Nonempty)
    (p z y : PWReader k → ℝ) (x d v : ℝ) (hd : 0 < d) (hv : 0 < v)
    (hp : ∀ e, 0 ≤ p e) (psum : (∑ e ∈ J, p e) = 1) (zsum : (∑ e ∈ J, z e) = x)
    (hc : ∀ e ∈ J, y e * v ≤ x * v - z e)
    (ht : ∀ e ∈ J, 0 ≤ 1 - p e ∧ (1 - p e) * d ≤ x - z e ∧
      x - z e ≤ (1 - p e) * y e + (1 - p e) * η) :
    ∃ e ∈ J, y e ≤ (1 - 1 / v) * x + ((J.card : ℝ) - 1) * η ∧
      (η = 0 → 1 - p e = 0) := by
  have sum : (∑ e ∈ J, (z e - p e * z e)) ≤
      ∑ e ∈ J, (z e - p e * x + (1 - p e) * η) * v :=
    Finset.sum_le_sum fun e he => localBound hv (ht e he).1 (hc e he) (ht e he).2.2
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one, psum, zsum, one_mul, sub_self, zero_add] at sum
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image J z hJ
  have mean : (∑ f ∈ J, p f * z f) ≤ z e := by
    calc
      _ ≤ ∑ f ∈ J, p f * z e :=
        Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (hmax f hf) (hp f)
      _ = z e := by rw [← Finset.sum_mul, psum, one_mul]
  have gap := (sub_le_sub_left mean x).trans sum
  refine ⟨e, he, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hv
    have hinv : (1 / v) * v = 1 := div_mul_cancel₀ _ hv.ne'
    rw [add_mul, mul_right_comm (1 - 1 / v) x v, sub_mul, one_mul, hinv]
    linarith only [hc e he, gap]
  · intro hz
    rw [hz, mul_zero, zero_mul] at gap
    exact le_antisymm (le_of_mul_le_mul_right
      (((ht e he).2.1.trans gap).trans_eq (zero_mul d).symm) hd) (ht e he).1

/-- Sum the single-deletion bounds over the representatives of a group,
then delete one with maximum discounted selection mass. -/
theorem S_drop_v1 (mass : T_disc_mass) : T_drop := by
  intro k a r _ _ hr _ _ δ η hδ hδ' _ b H μ mech erase G disj single test A sub success i hs
  let J := A ∩ G i
  let q (S : Finset (PWReader k)) := ∑ t, μ A S t
  let p := weight q
  let z := weight (PWDiscounted δ (μ A))
  let x := ∑ S, PWDiscounted δ (μ A) S
  let y (e : PWReader k) := ∑ S, PWDiscounted δ (μ (A.erase e)) S
  have legal := subreport single sub b
  have one := subreport single sub true
  have law := mech.1 A legal
  obtain ⟨raw, total, support⟩ := law.1 success
  obtain ⟨hn, hl, _⟩ := (mass k a H true δ hδ hδ' A success).1 _ law
  have meet := (test _ sub).mp success
  have qn (S) : 0 ≤ q S := Finset.sum_nonneg fun t _ => raw S t
  have qlist (S) (h : 0 < q S) : S ∈ PWLists a true A := by
    by_contra bad
    apply h.ne'
    exact Finset.sum_eq_zero fun t _ =>
      le_antisymm (le_of_not_gt fun ht => bad (support S t ht)) (raw S t)
  have psum : (∑ e ∈ J, p e) = 1 :=
    (sumWeight (J := J) qn (fun S h => uniqueHit disj test sub i (qlist S h))).trans total
  have zsum : (∑ e ∈ J, z e) = x :=
    sumWeight hn (fun S h => uniqueHit disj test sub i (hl S h))
  have hp (e) : 0 ≤ p e := by
    apply Finset.sum_nonneg
    intro S _
    split
    · exact qn S
    · exact le_rfl
  have absent (e) : PWAbsent (μ A) e = 1 - p e := absentEq _ _ total
  have ht (e) (he : e ∈ J) : 0 ≤ 1 - p e ∧ (1 - p e) * δ ^ H ≤ x - z e ∧
      x - z e ≤ (1 - p e) * y e + (1 - p e) * η := by
    rw [← absent]
    exact discountBounds hδ hδ' erase legal success (Finset.mem_inter.mp he).1 raw
  have hc (e) (he : e ∈ J) : y e * (4 * (r : ℝ)) ≤ x * (4 * (r : ℝ)) - z e := by
    obtain ⟨heA, heG⟩ := Finset.mem_inter.mp he
    have sub' := (Finset.erase_subset e A).trans sub
    have success' : PWOfferSuccess a (A.erase e) := by
      apply (test _ sub').mpr
      intro j
      by_cases hj : j = i
      · subst j
        rw [Finset.erase_inter, ← Finset.card_pos, Finset.card_erase_of_mem he]
        exact Nat.sub_pos_of_lt hs
      · rw [Finset.erase_inter, Finset.erase_eq_of_notMem (fun h =>
          Finset.disjoint_left.mp (disj i j (Ne.symm hj)) heG (Finset.mem_inter.mp h).2)]
        exact meet j
    have legal' := subreport single sub' b
    obtain ⟨hn', hl', _⟩ := (mass k a H true δ hδ hδ' _ success').1 _ (mech.1 _ legal')
    obtain ⟨j, hj⟩ := owner (one.1 heA)
    have hh : PWHides a A (A.erase e) j := by
      refine ⟨Finset.erase_subset _ _, ?_⟩
      intro f hf
      obtain ⟨hfA, hfB⟩ := Finset.mem_sdiff.mp hf
      have eq : f = e := by
        by_contra h
        exact hfB (Finset.mem_erase.mpr ⟨h, hfA⟩)
      exact eq.symm ▸ hj
    have cost := mech.2 A (A.erase e) j legal legal' hh
    rw [payoff r one heA hj hh.1 _ hn' hl', removeWeight hn' hl', sub_zero,
      payoff r one heA hj (Finset.Subset.refl _) _ hn hl] at cost
    exact cost
  have hv : 0 < 4 * (r : ℝ) := by exact_mod_cast (show 0 < 4 * r by omega)
  obtain ⟨e, he, hy, hz⟩ := bestName J (meet i) p z y x _ _ (pow_pos hδ H) hv hp psum zsum hc ht
  exact ⟨e, he, hy, fun h => (absent e).trans (hz h)⟩

end ProtectiveWithdrawal.Cards
