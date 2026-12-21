module

public import ProtectiveWithdrawal.Cards.Theorems.T_block_staff
public import ProtectiveWithdrawal.Cards.Theorems.T_shift_freq
public import ProtectiveWithdrawal.Cards.Theorems.T_tokens
public import ProtectiveWithdrawal.Cards.Theorems.T_day_layout
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k : ℕ}

-- Label a subset of the low dates by distinct copies of the required owners.
-- The unused low dates still reserve a shift.
private lemma lowLabels (T : ℕ) (low : Finset ℕ) (l : PWReader k → ℕ)
    (hsub : low ⊆ Finset.range T) (hl : (∑ i, l i) ≤ low.card) :
    ∃ r : ℕ → Option (Option (PWReader k)),
      (∀ u, r u = none ↔ u ∉ low) ∧
      (∀ i, (∑ u ∈ Finset.range T, if r u = some (some i) then 1 else 0) = l i) := by
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq hl
  let f : S ≃ (Σ i, Fin (l i)) := Fintype.equivOfCardEq (by simp [hc])
  let r (u : ℕ) : Option (Option (PWReader k)) :=
    if h : u ∈ S then some (some (f ⟨u, h⟩).1)
    else if u ∈ low then some none else none
  refine ⟨r, ?_, ?_⟩
  · intro u
    by_cases hu : u ∈ S
    · simp [r, hu, hS hu]
    · by_cases h : u ∈ low <;> simp [r, hu, h]
  intro i
  let c (u : ℕ) := if r u = some (some i) then 1 else 0
  calc
    (∑ u ∈ Finset.range T, c u) = ∑ u ∈ S, c u := by
      refine (Finset.sum_subset (hS.trans hsub) ?_).symm
      intro u _ hu
      by_cases h : u ∈ low <;> simp [c, r, hu, h]
    _ = ∑ u : S, c u := (Finset.sum_coe_sort S c).symm
    _ = ∑ u : S, if (f u).1 = i then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [c, r, u.property]
    _ = ∑ x : (Σ j, Fin (l j)), if x.1 = i then 1 else 0 :=
      f.sum_comp (fun x => if x.1 = i then (1 : ℕ) else 0)
    _ = l i := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · simp

private def staffFits (a : PWReader k) (r : Option (Option (PWReader k)))
    (x : Option (PWReader k) × Option (PWReader k)) (q : ℕ) (d : PWDay k) : Prop :=
  d.holder = a ∧ PWDayOK 2 q d ∧
    ∀ i, d.give i = 0 ∧
      d.back i = (if r = some (some i) then 1 else 0) +
        (if x.2 = some i then 1 else 0) ∧
      d.own i ≤ 1 ∧
      (x.1 = some i → d.own i = 1) ∧
      (r = none → x.2 = none → i ∈ PWActive a → d.own i = 1) ∧
      d.first i ≤ d.own i + 2 * (if x.2 = some i then 1 else 0) ∧
      (0 < d.first i → i ∈ PWActive a)

private lemma noToken {a : Option (PWReader k)} {E : Finset (PWReader k)}
    (ha : ∀ i, a = some i → i ∈ E) (hE : ∀ i, i ∉ E) : a = none := by
  cases a with
  | none => rfl
  | some i => exact (hE i (ha i rfl)).elim

/-- Fix low reservations first. Feed eligible workers to a causal token rule,
then choose a layout from today's data alone, even on paths on which the
block totals cannot be guaranteed. -/
theorem S_block_staff_v1 (freq : T_shift_freq) (tokens : T_tokens)
    (layout : T_day_layout) : T_block_staff := by
  unfold T_block_staff
  intro k T hk q low l b mark hsub hl hq
  obtain ⟨r, hr, hcount⟩ := lowLabels T low l hsub hl
  unfold T_shift_freq at freq
  unfold T_tokens at tokens
  unfold T_day_layout at layout
  obtain ⟨p, hcausal, hspec⟩ := tokens (2 * k + 1) T b mark
  let E (e : ℕ → PWReader k) (u : ℕ) :=
    (PWActive (e u)).filter fun _ => 2 ≤ k ∨ u ∉ low
  let chooseDay (u : ℕ) (a : PWReader k) (x : Option (PWReader k) × Option (PWReader k)) :=
    Classical.epsilon (staffFits a (r u) x (q u))
  refine ⟨fun e u => (chooseDay u (e u) (p (E e) u), (p (E e) u).2), ?_, ?_⟩
  · intro e e' u he
    have ht : p (E e) u = p (E e') u := by
      apply hcausal
      intro s hs
      dsimp only [E]
      rw [he s hs]
    simp only [ht, he u le_rfl]
  intro e he
  have enough : ∀ i : PWReader k, (∑ j, b j) + (if mark then 2 * k + 1 else 0) ≤
      ∑ u ∈ Finset.range T, if i ∈ E e u then 1 else 0 := by
    intro i
    simpa only [E, Finset.mem_filter] using he i
  obtain ⟨hpt, hm, hb, hfirst⟩ := hspec (E e) enough
  let x := p (E e)
  let d (u : ℕ) := chooseDay u (e u) (x u)
  have active (u : ℕ) (i : PWReader k) (hi : i ∈ E e u) : i ∈ PWActive (e u) :=
    (Finset.mem_filter.mp hi).1
  have fit (u : ℕ) (hu : u < T) : staffFits (e u) (r u) (x u) (q u) (d u) := by
    obtain ⟨hdisj, hma, hda⟩ := hpt u hu
    apply Classical.epsilon_spec (p := staffFits (e u) (r u) (x u) (q u))
    refine layout k hk (e u) (r u) (x u).1 (x u).2 (q u) ((freq.1 k hk).1 (e u))
      hdisj (fun i h => active u i (hma i h)) (fun i h => active u i (hda i h)) ?_ ?_
    · intro hk1 hn
      have empty : ∀ i, i ∉ E e u := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with h | h
        · omega
        · exact hn ((hr u).mpr h)
      exact ⟨noToken hma empty, noToken hda empty⟩
    · by_cases h : u ∈ low
      · have hn : r u ≠ none := fun heq => (hr u).mp heq h
        simpa only [ite_eq_right hn, ite_eq_left h] using hq u hu
      · simpa only [ite_eq_left ((hr u).mpr h), ite_eq_right h] using hq u hu
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨holder, ok, rows⟩ := fit u hu
    refine ⟨holder, ok, ?_⟩
    intro i
    obtain ⟨give, _, own, _, normal, first, work⟩ := rows i
    exact ⟨give, own, first, work, fun h => active u i ((hpt u hu).2.2 i h),
      fun h => normal ((hr u).mpr h)⟩
  · intro i
    refine ⟨hb i, ?_, ?_⟩
    · calc
        (∑ u ∈ Finset.range T, (d u).back i) =
            ∑ u ∈ Finset.range T, ((if r u = some (some i) then 1 else 0) +
              (if (p (E e) u).2 = some i then 1 else 0)) :=
          Finset.sum_congr rfl fun u hu => ((fit u (Finset.mem_range.mp hu)).2.2 i).2.1
        _ = l i + b i := by rw [Finset.sum_add_distrib, hcount i, hb i]
    · intro hmark
      calc
        1 = ∑ u ∈ Finset.range T, if (x u).1 = some i then 1 else 0 := by
          simpa only [hmark, ite_true] using (hm i).symm
        _ ≤ ∑ u ∈ Finset.range T, (d u).own i := by
          apply Finset.sum_le_sum
          intro u hu
          split
          · next h => exact le_of_eq (((fit u (Finset.mem_range.mp hu)).2.2 i).2.2.2.1 h).symm
          · exact Nat.zero_le _
  · intro hmark hk2 hsingle u hu i hi s hs hwork
    exact hfirst hmark hsingle u hu i hi s hs (Finset.mem_filter.mpr ⟨hwork, Or.inl hk2⟩)

end ProtectiveWithdrawal.Cards
