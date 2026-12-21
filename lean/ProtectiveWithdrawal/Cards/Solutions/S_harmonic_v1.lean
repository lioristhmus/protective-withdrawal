module

public import ProtectiveWithdrawal.Cards.Theorems.T_harmonic
public import ProtectiveWithdrawal.Cards.Theorems.T_bands
public import ProtectiveWithdrawal.Cards.Theorems.T_disc_mass
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private noncomputable def tailSum (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 2 n, 1 / (i : ℝ)

private lemma tailOne : tailSum 1 = 0 := by
  simp [tailSum]

private lemma tailSucc {n : ℕ} (hn : 1 ≤ n) :
    tailSum (n + 1) = 1 / ((n + 1 : ℕ) : ℝ) + tailSum n := by
  have hI : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold tailSum
  rw [hI, Finset.sum_insert (by simp)]

private lemma tailLog (n : ℕ) (hn : 1 ≤ n) : Real.log n - 1 ≤ tailSum n := by
  have aux : Real.log ((n : ℝ) + 1) - 1 ≤ tailSum n := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Nat.cast_one, one_add_one_eq_two, tailOne]
      linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    | succ k hk ih =>
      have hp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hq := add_pos hp zero_lt_one
      have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
      rw [Real.log_div hq.ne' hp.ne', add_div, div_self hp.ne'] at h
      rw [tailSucc hk, Nat.cast_add_one]
      linarith only [h, ih]
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact (sub_le_sub_right (Real.log_le_log hp (le_add_of_nonneg_right zero_le_one)) _).trans aux

-- A deletion of weight at least x/s changes mass from x to y.
private lemma stepLog {x y s v : ℝ} (hx : 0 < x) (hy : 0 < y) (hv : 0 < v)
    (h : y * v ≤ x * v - x / s) :
    1 / s ≤ (Real.log x - Real.log y) * v := by
  have hlog := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne', sub_mul (y / x), div_mul_cancel₀ _ hx.ne', one_mul] at hlog
  apply le_of_mul_le_mul_right _ hx
  rw [div_mul_eq_mul_div, one_mul]
  linarith only [h, mul_le_mul_of_nonneg_right hlog hv.le]

-- Local counting on successful subreports, as in the group product proof.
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
    {e : PWReader k} {s : ℝ} (hr : 3 ≤ r) (hx : 0 < ∑ S, PWDiscounted δ (μ A) S)
    (hy : 0 < ∑ S, PWDiscounted δ (μ (A.erase e)) S)
    (truth : PWTruthful a r (some b) δ μ) (one : PWReport a PWOfferMode.single A)
    (he : e ∈ A)
    (hn : ∀ S, 0 ≤ PWDiscounted δ (μ A) S)
    (hl : ∀ S, 0 < PWDiscounted δ (μ A) S → S ∈ PWLists a m A)
    (hn' : ∀ S, 0 ≤ PWDiscounted δ (μ (A.erase e)) S)
    (hl' : ∀ S, 0 < PWDiscounted δ (μ (A.erase e)) S → S ∈ PWLists a m (A.erase e))
    (hweight : (∑ S, PWDiscounted δ (μ A) S) / s ≤ weight (PWDiscounted δ (μ A)) e) :
    1 / s ≤ (Real.log (∑ S, PWDiscounted δ (μ A) S) -
      Real.log (∑ S, PWDiscounted δ (μ (A.erase e)) S)) * (4 * (r : ℝ)) := by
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
  have hv : 0 < 4 * (r : ℝ) := by exact_mod_cast (show 0 < 4 * r by omega)
  exact stepLog hx hy hv (h.trans (sub_le_sub_left hweight _))

private lemma sumStep {n : ℕ} {G : Fin n → Finset (PWReader k)}
    {A : Finset (PWReader k)} {e : PWReader k} {i : Fin n}
    (he : e ∈ A ∩ G i) (hi : 1 < (A ∩ G i).card)
    (same : ∀ j, j ≠ i → A.erase e ∩ G j = A ∩ G j) :
    (∑ j, tailSum (A ∩ G j).card) = 1 / ((A ∩ G i).card : ℝ) +
      ∑ j, tailSum (A.erase e ∩ G j).card := by
  have eq : tailSum (A ∩ G i).card = 1 / ((A ∩ G i).card : ℝ) +
      tailSum (A.erase e ∩ G i).card := by
    rw [Finset.erase_inter]
    have h := Finset.card_erase_add_one he
    have ht := tailSucc (show 1 ≤ ((A ∩ G i).erase e).card by omega)
    rw [h] at ht
    exact ht
  have rest : (∑ j ∈ Finset.univ.erase i, tailSum (A.erase e ∩ G j).card) =
      ∑ j ∈ Finset.univ.erase i, tailSum (A ∩ G j).card := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [same j (Finset.mem_erase.mp hj).1]
  rw [← Finset.add_sum_erase _ (fun j => tailSum (A ∩ G j).card) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => tailSum (A.erase e ∩ G j).card) (Finset.mem_univ i),
    eq, rest, add_assoc]

private lemma totalLoss (mass : T_disc_mass) (hr : 3 ≤ r) (hδ : 0 < δ) (hδ' : δ < 1)
    {b : Bool} {μ : PWMechanism k H} (mech : PWMechanismOK a r (some b) m δ μ)
    {G : Fin (PWWidth r) → Finset (PWReader k)}
    (disj : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (single : PWReport a PWOfferMode.single (Finset.univ.biUnion G))
    (test : ∀ A : Finset (PWReader k), A ⊆ Finset.univ.biUnion G →
      (PWOfferSuccess a A ↔ ∀ i, (A ∩ G i).Nonempty))
    (A : Finset (PWReader k)) :
    A ⊆ Finset.univ.biUnion G → PWOfferSuccess a A →
    (∑ i, tailSum (A ∩ G i).card) ≤
      (Real.log (∑ S, PWDiscounted δ (μ A) S) - Real.log (δ ^ H)) * (4 * (r : ℝ)) := by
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
      obtain ⟨hn', hl', lo', _⟩ := valid _ sub' success'
      have step := removeStep hr ((pow_pos hδ H).trans_le lo) ((pow_pos hδ H).trans_le lo')
        mech.2 (subreport single sub true) heA hn hl hn' hl' hw
      rw [sumStep he hi same]
      apply (add_le_add step (ih _ (Finset.erase_ssubset heA) sub' success')).trans
      rw [← add_mul, sub_add_sub_cancel]
    · have allOne (i) : (A ∩ G i).card = 1 :=
        le_antisymm (le_of_not_gt fun h => big ⟨i, h⟩) (Finset.card_pos.mpr (meet i))
      simp only [allOne, tailOne, Finset.sum_const_zero]
      exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log (pow_pos hδ H) lo)) (by positivity)

/-- Equal groups give the finite sum by successively deleting an offer
of at least average weight. The total loss in log discount is at most
the one allowed by the deadline. -/
theorem S_harmonic_v1 (bands : T_bands) (mass : T_disc_mass) : T_harmonic := by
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
  have hv : 0 < 4 * (r : ℝ) := by exact_mod_cast (show 0 < 4 * r by omega)
  constructor
  · obtain ⟨_, _, lower, upper⟩ :=
      (mass k a H m δ hδ hδ' A success).1 _ (mech.1 A (subreport single (Finset.Subset.refl _) b))
    have bound := totalLoss mass hr hδ hδ' mech disj single test A (Finset.Subset.refl _) success
    simp only [count, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.log_pow] at bound
    have hx := Real.log_le_log ((pow_pos hδ H).trans_le lower) upper
    rw [Real.log_one] at hx
    change ((PWWidth r : ℝ) / (4 * (r : ℝ))) * tailSum d ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ hv, one_div, Real.log_inv]
    linarith only [bound, mul_le_mul_of_nonneg_right hx hv.le]
  · exact mul_le_mul_of_nonneg_left (tailLog d hd) (div_nonneg (Nat.cast_nonneg _) hv.le)

end ProtectiveWithdrawal.Cards
