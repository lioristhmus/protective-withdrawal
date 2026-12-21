module

public import ProtectiveWithdrawal.Cards.Theorems.T_exact_score
public import ProtectiveWithdrawal.Cards.Theorems.T_coherence
public import ProtectiveWithdrawal.Cards.Theorems.T_plan_count
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k a r : ℕ}

private lemma higherDigit {b i j x y : ℕ} (hi : i < j) (hx : x < b) :
    b * i + x < b * j + y := by
  have h := Nat.mul_le_mul_left b (show i + 1 ≤ j from hi)
  rw [Nat.mul_succ] at h
  omega

-- Rank the patterns by number of distinct names, with an arbitrary
-- fixed enumeration of all patterns to break ties.
private def nameCount (p : Fin r → Bool × Bool) : ℕ :=
  4 * r - (Finset.univ.filter fun t => (p t).1 = true).card -
    (Finset.univ.filter fun t => (p t).2 = true).card

private lemma nameCount_eq (count : T_plan_count)
    (hk : 1 ≤ k) (ha : 2 ≤ a) (hr : 3 ≤ r) (ho : r % 2 = 1)
    (hn : 2 * k + 1 = r * (2 * a + 1)) (c : PWPlan a r) :
    nameCount (PWPattern c) = (PWSelected k c).card := by
  have h := (count k a r hk ha hr ho hn).2.2.2 c
  simp only [nameCount, PWPattern, decide_eq_true_eq]
  omega

private noncomputable def sortKey (p : Fin r → Bool × Bool) : ℕ :=
  Fintype.card (Fin r → Bool × Bool) * nameCount p +
    (Fintype.equivFin (Fin r → Bool × Bool) p).val

private lemma sortKey_lt {p q : Fin r → Bool × Bool} (h : nameCount p < nameCount q) :
    sortKey p < sortKey q :=
  higherDigit h (Fintype.equivFin (Fin r → Bool × Bool) p).isLt

private lemma sortKey_inj {p q : Fin r → Bool × Bool} (h : sortKey p = sortKey q) : p = q := by
  rcases lt_trichotomy (nameCount p) (nameCount q) with hl | he | hg
  · exact False.elim ((sortKey_lt hl).ne h)
  · unfold sortKey at h
    rw [he] at h
    exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))
  · exact False.elim ((sortKey_lt hg).ne h.symm)

private noncomputable def patRank (p : Fin r → Bool × Bool) : ℕ :=
  (Finset.univ.filter fun q : Fin r → Bool × Bool => sortKey q < sortKey p).card

private lemma rank_lt {p q : Fin r → Bool × Bool} (h : sortKey p < sortKey q) :
    patRank p < patRank q := by
  unfold patRank
  apply Finset.card_lt_card
  constructor
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hu).2.trans h)⟩
  · intro sub
    have bad := sub (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp bad).2

private lemma rank_bound (p : Fin r → Bool × Bool) : patRank p < 4 ^ r := by
  have card : Fintype.card (Fin r → Bool × Bool) = 4 ^ r := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  rw [← card]
  unfold patRank
  apply Finset.card_lt_univ_of_notMem (x := p)
  intro h
  exact lt_irrefl (sortKey p) (Finset.mem_filter.mp h).2

private def weight (c : PWPlan a r) : ℕ := ∑ u, (c u).val

private noncomputable def score (c : PWPlan a r) : ℕ :=
  (4 * r * a + 1) * patRank (PWPattern c) + weight c

private lemma weight_bound (c : PWPlan a r) : weight c < 4 * r * a + 1 := by
  have h : weight c ≤ ∑ _u : Fin r × Fin 4, a :=
    Finset.sum_le_sum fun u _ => (c u).isLt.le
  rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.mul_comm r 4] at h
  exact Nat.lt_succ_of_le h

private lemma score_bound (c : PWPlan a r) : score c ≤ (4 * r * a + 1) * 4 ^ r :=
  (higherDigit (y := 0) (rank_bound (PWPattern c)) (weight_bound c)).le

private lemma score_lt {c d : PWPlan a r}
    (h : sortKey (PWPattern c) < sortKey (PWPattern d)) : score c < score d :=
  higherDigit (rank_lt h) (weight_bound c)

private lemma same_pattern {c d : PWPlan a r} (h : score c = score d) :
    PWPattern c = PWPattern d := by
  rcases lt_trichotomy (sortKey (PWPattern c)) (sortKey (PWPattern d)) with hl | he | hg
  · exact False.elim ((score_lt hl).ne h)
  · exact sortKey_inj he
  · exact False.elim ((score_lt hg).ne h.symm)

-- At fixed flags the strict and non-strict comparisons are both
-- preserved when each position is replaced by its smaller index.
private def smaller (c d : PWPlan a r) : PWPlan a r := fun u => min (c u) (d u)

private lemma smaller_coherent {c d : PWPlan a r} (hc : PWCoherent c) (hd : PWCoherent d) :
    PWCoherent (smaller c d) := by
  intro t
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc t
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hd t
  exact ⟨min_le_min h1 g1, min_le_min h2 g2, min_le_min h3 g3,
    min_le_min h4 g4, min_le_min h5 g5, min_le_min h6 g6⟩

private lemma smaller_flag {x y z w : Fin a} (h : x ≤ y) (g : z ≤ w)
    (hf : decide (x = y) = decide (z = w)) :
    decide (min x z = min y w) = decide (x = y) := by
  by_cases hx : x = y
  · have hz : z = w := by simpa [hx] using hf.symm
    simp [hx, hz]
  · have hz : z ≠ w := by simpa [hx] using hf.symm
    have ht : min x z < min y w :=
      lt_min ((min_le_left _ _).trans_lt (lt_of_le_of_ne h hx))
        ((min_le_right _ _).trans_lt (lt_of_le_of_ne g hz))
    simp [hx, ht.ne]

private lemma smaller_pattern {c d : PWPlan a r} (hc : PWCoherent c) (hd : PWCoherent d)
    (hp : PWPattern c = PWPattern d) : PWPattern (smaller c d) = PWPattern c := by
  funext t
  exact Prod.ext (smaller_flag (hc t).1 (hd t).1 (congrArg Prod.fst (congrFun hp t)))
    (smaller_flag (hc t).2.1 (hd t).2.1 (congrArg Prod.snd (congrFun hp t)))

private lemma smaller_available {c d : PWPlan a r} {A : Finset (PWReader k)}
    (hc : PWSelected k c ⊆ A) (hd : PWSelected k d ⊆ A) :
    PWSelected k (smaller c d) ⊆ A := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  change PWSlot k a u.1.val (min (c u) (d u)).val (u.2.val % 2) ∈ A
  rcases le_total (c u) (d u) with h | h
  · rw [min_eq_left h]
    exact hc (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  · rw [min_eq_right h]
    exact hd (Finset.mem_image.mpr ⟨u, hu, rfl⟩)

private def optimal (A : Finset (PWReader k)) (c : PWPlan a r) : Prop :=
  PWCoherent c ∧ PWSelected k c ⊆ A ∧
    ∀ d : PWPlan a r, PWCoherent d → PWSelected k d ⊆ A → score c ≤ score d

private lemma exists_optimal (ha : 2 ≤ a)
    (test : ∀ A : Finset (PWReader k), PWOfferSuccess a A ↔
      ∃ c : PWPlan a r, PWCoherent c ∧ PWSelected k c ⊆ A) (A : Finset (PWReader k)) :
    ∃ c : PWPlan a r, PWOfferSuccess a A → optimal A c := by
  classical
  by_cases h : PWOfferSuccess a A
  · let s := Finset.univ.filter fun c : PWPlan a r => PWCoherent c ∧ PWSelected k c ⊆ A
    have mem (c : PWPlan a r) : c ∈ s ↔ PWCoherent c ∧ PWSelected k c ⊆ A := by simp [s]
    obtain ⟨d, hd⟩ := (test A).mp h
    obtain ⟨c, hc, hmin⟩ := s.exists_min_image score ⟨d, (mem d).mpr hd⟩
    obtain ⟨hco, hsub⟩ := (mem c).mp hc
    exact ⟨c, fun _ => ⟨hco, hsub, fun e he hs => hmin e ((mem e).mpr ⟨he, hs⟩)⟩⟩
  · exact ⟨fun _ => ⟨0, by omega⟩, fun hs => (h hs).elim⟩

private lemma strict_coordinate {c d : PWPlan a r} (hp : PWPattern c = PWPattern d)
    (hle : ∀ u, c u ≤ d u) (u : Fin r × Fin 4) (hu : c u < d u) :
    score c < score d := by
  unfold score
  rw [hp]
  apply Nat.add_lt_add_left
  exact Finset.sum_lt_sum (fun i _ => Fin.le_def.mp (hle i))
    ⟨u, Finset.mem_univ _, Fin.lt_def.mp hu⟩

-- If a competitor lowers even one coordinate, the pointwise minimum
-- would lower the score at the same rank. Hence the optimizer is least
-- in its pattern, including coordinates repeated within a block.
private lemma least_in_pattern {A : Finset (PWReader k)} {c d : PWPlan a r}
    (hc : optimal A c) (hd : PWCoherent d) (hs : PWSelected k d ⊆ A)
    (hp : PWPattern c = PWPattern d) : ∀ u, c u ≤ d u := by
  intro u
  by_contra! h
  have ht : smaller c d u < c u := (min_le_right _ _).trans_lt h
  have lower := strict_coordinate (smaller_pattern hc.1 hd hp)
    (fun _ => min_le_left _ _) u ht
  exact lower.not_ge (hc.2.2 _ (smaller_coherent hc.1 hd) (smaller_available hc.2.1 hs))

private lemma unique_optimal {A : Finset (PWReader k)} {c d : PWPlan a r}
    (hc : optimal A c) (hd : PWCoherent d) (hs : PWSelected k d ⊆ A)
    (he : score c = score d) : d = c := by
  have hp := same_pattern he
  have hle := least_in_pattern hc hd hs hp
  funext u
  exact le_antisymm (le_of_not_gt (fun h => (strict_coordinate hp hle u h).ne he)) (hle u)

private lemma minimum_list
    (test : ∀ A : Finset (PWReader k), PWOfferSuccess a A ↔
      ∃ c : PWPlan a r, PWCoherent c ∧ PWSelected k c ⊆ A)
    (sizes : ∀ c : PWPlan a r, nameCount (PWPattern c) = (PWSelected k c).card)
    {A : Finset (PWReader k)} {c : PWPlan a r} (hc : optimal A c) :
    PWSelected k c ∈ PWLists a true A := by
  classical
  have hmin (S : Finset (PWReader k)) (hs : S ⊆ A) (h : PWOfferSuccess a S) :
      (PWSelected k c).card ≤ S.card := by
    obtain ⟨d, hd, hsub⟩ := (test S).mp h
    refine le_trans ?_ (Finset.card_le_card hsub)
    rw [← sizes c, ← sizes d]
    apply le_of_not_gt
    intro hlt
    exact (score_lt (sortKey_lt hlt)).not_ge (hc.2.2 d hd (hsub.trans hs))
  have hm : PWMinimalList a (PWSelected k c) := by
    refine ⟨(test _).mpr ⟨c, hc.1, Finset.Subset.refl _⟩, ?_⟩
    intro e he h
    exact (Finset.card_erase_lt_of_mem he).not_ge
      (hmin _ ((Finset.erase_subset _ _).trans hc.2.1) h)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hc.2.1, by simpa using hm⟩

/-- Minimize the rank-and-coordinate score on all available coherent
plans. Its optimizer has minimum cardinality and is unique. A surviving
optimizer remains optimal under restriction to any subreport. -/
theorem S_exact_score_v1 (coherence : T_coherence) (count : T_plan_count) : T_exact_score := by
  intro k a r hk ha hr ho hn
  have test := coherence k a r hk ha hr ho hn
  have sizes := nameCount_eq count hk ha hr ho hn
  let C := fun A => Classical.choose (exists_optimal ha test A)
  have best (A) : PWOfferSuccess a A → optimal A (C A) :=
    Classical.choose_spec (exists_optimal ha test A)
  refine ⟨fun A => PWSelected k (C A), fun A => score (C A), ?_⟩
  intro A hA
  have ca := best A hA
  refine ⟨minimum_list test sizes ca, score_bound _, ?_⟩
  intro B hBA hB
  have cb := best B hB
  have sub := cb.2.1.trans hBA
  have mono := ca.2.2 _ cb.1 sub
  have same (h : score (C A) = score (C B)) :
      PWSelected k (C B) = PWSelected k (C A) ∧ score (C B) = score (C A) :=
    ⟨congrArg (PWSelected k) (unique_optimal ca cb.1 sub h), h.symm⟩
  constructor
  · intro hs
    exact same (le_antisymm mono (cb.2.2 _ ca.1 hs))
  · exact mono.eq_or_lt.imp_left same

end ProtectiveWithdrawal.Cards
