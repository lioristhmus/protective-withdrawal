module

public import ProtectiveWithdrawal.Cards.Theorems.T_two_offers
public import ProtectiveWithdrawal.Cards.Theorems.T_discount_policy
public import ProtectiveWithdrawal.Cards.Theorems.T_offer_tools
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- Normalize the excess cost by the payoff under a minimum completion.
private lemma excessRatio {r m n : ℕ} (hr : 3 ≤ r) (hm : m ≤ n) (hn : n ≤ 2 * r) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 / 2 ∧
      b * (4 * (r : ℝ) - (m : ℝ)) = (n : ℝ) - (m : ℝ) := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (n : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  have pos : 0 < 4 * (r : ℝ) - m := by linarith only [hr', hn', hm']
  refine ⟨((n : ℝ) - m) / (4 * (r : ℝ) - m),
    div_nonneg (sub_nonneg.mpr hm') pos.le, (div_le_iff₀ pos).mpr ?_,
    div_mul_cancel₀ _ pos.ne'⟩
  linarith only [hn', show (0 : ℝ) ≤ m from Nat.cast_nonneg m]

-- The probability of taking all names from a department is proportional
-- to the other department's ratio. With two zero ratios either list works.
private lemma splitProbability {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧ p * b = q * c := by
  rcases (add_nonneg hb hc).eq_or_lt with hz | hp
  · have eb : b = 0 := by linarith
    exact ⟨1, 0, zero_le_one, le_rfl, add_zero _, by rw [eb, mul_zero, zero_mul]⟩
  · refine ⟨c / (b + c), b / (b + c), div_nonneg hc hp.le, div_nonneg hb hp.le, ?_, ?_⟩
    · rw [← add_div, add_comm c b, div_self hp.ne']
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm c b]

private lemma payment {p q b z x v n m : ℝ}
    (hs : p + q = 1) (he : b * (v - m) = n - m) (hz : p * b = z)
    (hx : x * (1 - z) = 3 / 4) :
    x * p * (v - n) + x * q * (v - m) = 3 / 4 * (v - m) := by
  calc
    _ = x * (p + q) * (v - m) - x * p * (n - m) := by ring
    _ = x * (1 - z) * (v - m) := by rw [hs, ← he, ← hz]; ring
    _ = _ := by rw [hx]

-- Return the two discounted masses directly. The common relative loss z
-- satisfies 2z ≤ p/2 + q/2, so discounting by (3/4)/(1-z) is feasible.
private lemma twoMasses {r m n l t : ℕ} (hr : 3 ≤ r)
    (hm : m ≤ n) (hn : n ≤ 2 * r) (hl : l ≤ t) (ht : t ≤ 2 * r) :
    ∃ u w : ℝ, 0 ≤ u ∧ 0 ≤ w ∧ 3 / 4 ≤ u + w ∧ u + w ≤ 1 ∧
      u * (4 * (r : ℝ) - n) + w * (4 * (r : ℝ) - m) = 3 / 4 * (4 * (r : ℝ) - m) ∧
      u * (4 * (r : ℝ) - l) + w * (4 * (r : ℝ) - t) = 3 / 4 * (4 * (r : ℝ) - l) := by
  obtain ⟨b, hb, hb', eb⟩ := excessRatio hr hm hn
  obtain ⟨c, hc, hc', ec⟩ := excessRatio hr hl ht
  obtain ⟨p, q, hp, hq, hs, he⟩ := splitProbability hb hc
  let z := p * b
  have lo : 0 ≤ z := mul_nonneg hp hb
  have hi : z ≤ 1 / 4 := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_left hb' hp, mul_le_mul_of_nonneg_left hc' hq, hs, he]
  let x := (3 / 4) / (1 - z)
  have pos : 0 < 1 - z := by linarith only [hi]
  have xl : 3 / 4 ≤ x := (le_div_iff₀ pos).mpr (by linarith only [lo])
  have xu : x ≤ 1 := (div_le_one₀ pos).mpr (by linarith only [hi])
  have xp : 0 ≤ x := by linarith only [xl]
  have hx : x * (1 - z) = 3 / 4 := div_mul_cancel₀ _ pos.ne'
  refine ⟨x * p, x * q, mul_nonneg xp hp, mul_nonneg xp hq, ?_, ?_,
    payment hs eb rfl hx, ?_⟩
  · rwa [← mul_add, hs, mul_one]
  · rwa [← mul_add, hs, mul_one]
  · rw [add_comm]
    exact payment (show q + p = 1 by rw [add_comm, hs]) ec he.symm hx

variable {k : ℕ}

private lemma listIff {S A : Finset (PWReader k)} :
    S ∈ PWLists 2 false A ↔ S ⊆ A ∧ PWOfferSuccess 2 S := by
  classical
  simp [PWLists]

private lemma chargeMono {S A : Finset (PWReader k)} (h : S ⊆ A) (j : Fin 2) :
    PWCharge 2 S j ≤ PWCharge 2 A j :=
  Finset.card_le_card (Finset.inter_subset_inter_right h)

-- Start with a successful list minimizing j's charge. Adjoin every
-- offered name in i. The two residue pairs are disjoint.
private lemma completeList (mono : ∀ S T : Finset (PWReader k), S ⊆ T →
    PWOfferSuccess 2 S → PWOfferSuccess 2 T)
    {A : Finset (PWReader k)} (ok : PWOfferSuccess 2 A) (i j : Fin 2) (hne : i ≠ j) :
    ∃ S ∈ PWLists 2 false A, PWCharge 2 S i = PWCharge 2 A i ∧
      ∀ T ∈ PWLists 2 false A, PWCharge 2 S j ≤ PWCharge 2 T j := by
  have ne : (PWLists 2 false A).Nonempty :=
    ⟨A, listIff.mpr ⟨Finset.Subset.refl _, ok⟩⟩
  obtain ⟨U, hu, huMin⟩ := (PWLists 2 false A).exists_min_image (fun U => PWCharge 2 U j) ne
  obtain ⟨sub, success⟩ := listIff.mp hu
  let S := U ∪ (A ∩ PWDept k 2 i.val)
  have us : U ⊆ S := Finset.subset_union_left
  have sa : S ⊆ A := Finset.union_subset sub Finset.inter_subset_left
  refine ⟨S, listIff.mpr ⟨sa, mono U S us success⟩, le_antisymm (chargeMono sa i) ?_, ?_⟩
  · apply Finset.card_le_card
    intro e he
    exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr he), (Finset.mem_inter.mp he).2⟩
  · intro T ht
    apply le_trans _ (huMin T ht)
    apply Finset.card_le_card
    intro e he
    obtain ⟨hS, hj⟩ := Finset.mem_inter.mp he
    refine Finset.mem_inter.mpr ⟨?_, hj⟩
    rcases Finset.mem_union.mp hS with hu' | hi
    · exact hu'
    · have hi' := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      have hj' := (Finset.mem_filter.mp hj).2
      exact (hne (Fin.ext (by omega))).elim

-- Encode the payoff as three quarters of the best payoff over all
-- successful lists. Its monotonicity will follow from list inclusion.
private def reportMass (r : ℕ) (A : Finset (PWReader k))
    (Q : Finset (PWReader k) → ℝ) : Prop :=
  (∀ S, 0 ≤ Q S) ∧ (∀ S, 0 < Q S → S ∈ PWLists 2 false A) ∧
    3 / 4 ≤ (∑ S, Q S) ∧ (∑ S, Q S) ≤ 1 ∧
    ∀ j : Fin 2, ∃ U ∈ PWLists 2 false A,
      (∀ T ∈ PWLists 2 false A, PWCharge 2 U j ≤ PWCharge 2 T j) ∧
      (∑ S, Q S * (4 * (r : ℝ) - (PWCharge 2 S j : ℝ))) =
        3 / 4 * (4 * (r : ℝ) - (PWCharge 2 U j : ℝ))

private lemma makeMass {r : ℕ} (hr : 3 ≤ r)
    (mono : ∀ S T : Finset (PWReader k), S ⊆ T → PWOfferSuccess 2 S → PWOfferSuccess 2 T)
    {A : Finset (PWReader k)} (ok : PWOfferSuccess 2 A)
    (bound : ∀ j, PWCharge 2 A j ≤ 2 * r) :
    ∃ Q, reportMass r A Q := by
  obtain ⟨S, hs, hs0, hs1⟩ := completeList mono ok 0 1 (by decide)
  obtain ⟨T, ht, ht1, ht0⟩ := completeList mono ok 1 0 (by decide)
  obtain ⟨u, w, hu, hw, lo, hi, pay0, pay1⟩ := twoMasses hr
    (chargeMono (listIff.mp ht).1 0) (bound 0)
    (chargeMono (listIff.mp hs).1 1) (bound 1)
  let Q := fun U => (if U = S then u else 0) + (if U = T then w else 0)
  have total : (∑ U, Q U) = u + w := by simp [Q, Finset.sum_add_distrib]
  have pay (j : Fin 2) :
      (∑ U, Q U * (4 * (r : ℝ) - (PWCharge 2 U j : ℝ))) =
      u * (4 * (r : ℝ) - (PWCharge 2 S j : ℝ)) +
      w * (4 * (r : ℝ) - (PWCharge 2 T j : ℝ)) := by
    simp [Q, add_mul, ite_mul, Finset.sum_add_distrib]
  refine ⟨Q, ?_, ?_, lo.trans_eq total.symm, total.trans_le hi, ?_⟩
  · intro U
    unfold Q
    apply add_nonneg
    · split
      · exact hu
      · exact le_rfl
    · split
      · exact hw
      · exact le_rfl
  · intro U hp
    by_cases h : U = S
    · exact h.symm ▸ hs
    by_cases g : U = T
    · exact g.symm ▸ ht
    simp [Q, h, g] at hp
  · intro j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · refine ⟨T, ht, ht0, ?_⟩
      rw [pay, hs0]
      exact pay0
    · refine ⟨S, hs, hs1, ?_⟩
      rw [pay, ht1]
      exact pay1

/-- For each report mix two completions, with discounted masses added
even if their lists coincide. An omission preserving success can only
restrict the lists over which the department minimizes its charge. -/
theorem S_two_offers_v1 (policy : T_discount_policy) (offers : T_offer_tools) :
    T_two_offers := by
  classical
  intro k r δ H hk hr hodd hn hd hd' deadline
  obtain ⟨_, mono, _, charges, _⟩ := offers k 2 r hk le_rfl hr hodd hn
  apply (policy k 2 r PWOfferMode.individual false δ H hk le_rfl hr hodd hn hd hd').mpr
  have existsMass (A : Finset (PWReader k)) :
      ∃ Q, PWReport 2 PWOfferMode.individual A → PWOfferSuccess 2 A → reportMass r A Q := by
    by_cases h : PWReport 2 PWOfferMode.individual A ∧ PWOfferSuccess 2 A
    · obtain ⟨Q, hQ⟩ := makeMass hr mono h.2 (charges A h.1.1).2.1
      exact ⟨Q, fun _ _ => hQ⟩
    · exact ⟨fun _ => 0, fun legal ok => (h ⟨legal, ok⟩).elim⟩
  let q := fun A => (existsMass A).choose
  have spec (A : Finset (PWReader k)) (legal : PWReport 2 PWOfferMode.individual A)
      (ok : PWOfferSuccess 2 A) : reportMass r A (q A) :=
    (existsMass A).choose_spec legal ok
  refine ⟨q, ?_, ?_⟩
  · intro A legal ok
    obtain ⟨pos, support, lo, hi, _⟩ := spec A legal ok
    exact ⟨pos, support, deadline.trans lo, hi⟩
  · intro A B j legalA legalB hide okB
    have okA := mono B A hide.1 okB
    obtain ⟨S, _, minS, payS⟩ := (spec A legalA okA).2.2.2.2 j
    obtain ⟨T, ht, _, payT⟩ := (spec B legalB okB).2.2.2.2 j
    obtain ⟨sub, success⟩ := listIff.mp ht
    have le := minS T (listIff.mpr ⟨sub.trans hide.1, success⟩)
    rw [payT, payS]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr le) _) (by norm_num)

end ProtectiveWithdrawal.Cards
