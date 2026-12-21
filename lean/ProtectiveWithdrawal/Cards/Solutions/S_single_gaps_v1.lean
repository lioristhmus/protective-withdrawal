module

public import ProtectiveWithdrawal.Cards.Theorems.T_single_gaps
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {a l m : ℕ} {T : Finset (PWReader a)}

private lemma at_val {j : ℕ} (h : j ≤ 2 * a) : (PWAt a j).val = j :=
  Nat.mod_eq_of_lt (by omega)

private lemma at_ne {i j : ℕ} (h : i < j) (hj : j ≤ 2 * a) :
    PWAt a i ≠ PWAt a j := by
  intro he
  have he' := congrArg Fin.val he
  rw [at_val (h.le.trans hj), at_val hj] at he'
  omega

private lemma at_wrap (a x : ℕ) : PWAt a (2 * a + 1 + x) = PWAt a x := by
  apply Fin.ext
  change (2 * a + 1 + x) % (2 * a + 1) = x % (2 * a + 1)
  rw [Nat.add_comm, Nat.add_mod_right]

-- Index i denotes the first place after a selected name or the start
-- of the interval. The selected endpoint j is preceded by j-i omissions.
private def segment (l : ℕ) (T : Finset (PWReader a)) : Prop :=
  PWAt a (2 * a) ∈ T ∧ (∀ e ∈ T, l ≤ e.val) ∧
  ∀ i j : ℕ, l ≤ i → i ≤ j → j ≤ 2 * a →
    (i = l ∨ PWAt a (i - 1) ∈ T) → PWAt a j ∈ T →
    (∀ z : ℕ, i ≤ z → z < j → PWAt a z ∉ T) → (j - i) % 2 = 0

private lemma segment_zero :
    segment 0 T ↔ PWAt a (2 * a) ∈ T ∧ PWOddGaps T := by
  constructor
  · rintro ⟨hN, _, h⟩
    refine ⟨hN, ?_⟩
    intro t d hd _ ht hend habs
    let i := (t + 1) % (2 * a + 1)
    have hi : i < 2 * a + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    have shift (x : ℕ) : PWAt a (i + x) = PWAt a (t + 1 + x) := by
      apply Fin.ext
      exact Nat.mod_add_mod _ _ _
    have pred : i = 0 ∨ PWAt a (i - 1) ∈ T := by
      by_cases hz : i = 0
      · exact Or.inl hz
      right
      have ht' : t % (2 * a + 1) < 2 * a + 1 := Nat.mod_lt _ (Nat.succ_pos _)
      have eq : (t % (2 * a + 1) + 1) % (2 * a + 1) = i := Nat.mod_add_mod _ _ _
      have lt : t % (2 * a + 1) + 1 < 2 * a + 1 := by
        by_contra hn
        rw [show t % (2 * a + 1) + 1 = 2 * a + 1 by omega, Nat.mod_self] at eq
        exact hz eq.symm
      rw [Nat.mod_eq_of_lt lt] at eq
      have e : PWAt a (i - 1) = PWAt a t := by
        apply Fin.ext
        rw [at_val (by omega)]
        change i - 1 = t % (2 * a + 1)
        omega
      rwa [e]
    have absent (z : ℕ) (hz : i ≤ z) (hz' : z < i + (d - 1)) : PWAt a z ∉ T := by
      have ez := shift (z - i)
      rw [show i + (z - i) = z by omega, Nat.add_assoc] at ez
      rw [ez]
      exact habs _ (by omega) (by omega)
    have bound : i + (d - 1) ≤ 2 * a := by
      by_contra hn
      exact absent (2 * a) (by omega) (by omega) hN
    have hlast : PWAt a (i + (d - 1)) ∈ T := by
      rw [shift, show t + 1 + (d - 1) = t + d by omega]
      exact hend
    have := h i _ (Nat.zero_le _) (by omega) bound pred hlast absent
    omega
  · rintro ⟨hN, h⟩
    refine ⟨hN, fun _ _ => Nat.zero_le _, ?_⟩
    intro i j _ hij hj hstart he habs
    have hs : PWAt a (2 * a + i) ∈ T := by
      rcases hstart with rfl | hp
      · exact hN
      by_cases hi : i = 0
      · simpa [hi] using hN
      rw [show 2 * a + i = 2 * a + 1 + (i - 1) by omega, at_wrap]
      exact hp
    have hlast : PWAt a (2 * a + i + (j - i + 1)) ∈ T := by
      rw [show 2 * a + i + (j - i + 1) = 2 * a + 1 + j by omega, at_wrap]
      exact he
    have empty (x : ℕ) (hx : 0 < x) (hxd : x < j - i + 1) :
        PWAt a (2 * a + i + x) ∉ T := by
      rw [show 2 * a + i + x = 2 * a + 1 + (i + x - 1) by omega, at_wrap]
      exact habs _ (by omega) (by omega)
    have := h _ _ (by omega) (by omega) hs hlast empty
    omega

private lemma segment_low (h : segment l T) {i : ℕ} (hi : i ≤ 2 * a)
    (he : PWAt a i ∈ T) : l ≤ i := by
  have hv := h.2.1 _ he
  rwa [at_val hi] at hv

-- Remove the first selected position and move the boundary one step.
private lemma segment_erase (hl : l < 2 * a) (ht : PWAt a l ∈ T) :
    segment l T ↔ segment (l + 1) (T.erase (PWAt a l)) := by
  have later (x : ℕ) (hx : l < x) (hN : x ≤ 2 * a) :
      PWAt a x ∈ T.erase (PWAt a l) ↔ PWAt a x ∈ T :=
    Finset.mem_erase.trans (and_iff_right (at_ne hx hN).symm)
  constructor
  · rintro ⟨hN, hmin, h⟩
    refine ⟨(later _ hl le_rfl).mpr hN, ?_, ?_⟩
    · intro e he
      obtain ⟨hne, hem⟩ := Finset.mem_erase.mp he
      have hle := hmin e hem
      have hne' : e.val ≠ l := by
        intro heq
        exact hne (Fin.ext (heq.trans (at_val hl.le).symm))
      omega
    · intro i j hi hij hj hp he habs
      have pred : PWAt a (i - 1) ∈ T := by
        rcases hp with rfl | hp
        · exact ht
        exact (Finset.mem_erase.mp hp).2
      refine h i j (by omega) hij hj (Or.inr pred) (Finset.mem_erase.mp he).2 ?_
      intro z hz hz' hm
      exact habs z hz hz' ((later z (by omega) (by omega)).mpr hm)
  · rintro ⟨hN, hmin, h⟩
    refine ⟨(Finset.mem_erase.mp hN).2, ?_, ?_⟩
    · intro e he
      by_cases eq : e = PWAt a l
      · rw [eq, at_val hl.le]
      exact (Nat.le_succ l).trans (hmin e (Finset.mem_erase.mpr ⟨eq, he⟩))
    · intro i j hi hij hj hp he habs
      by_cases eq : i = l
      · by_cases ej : j = l
        · omega
        exact (habs l (by omega) (by omega) ht).elim
      have pred : i = l + 1 ∨ PWAt a (i - 1) ∈ T.erase (PWAt a l) := by
        by_cases h1 : i = l + 1
        · exact Or.inl h1
        exact Or.inr ((later (i - 1) (by omega) (by omega)).mpr (hp.resolve_left eq))
      refine h i j (by omega) hij hj pred ((later _ (by omega) hj).mpr he) ?_
      exact fun z hz hz' hm => habs z hz hz' (Finset.mem_erase.mp hm).2

-- Otherwise the next name must be omitted too. Removing this pair
-- shortens only the first run of omissions, preserving its parity.
private lemma segment_skip (hl : l < 2 * a) (ht : PWAt a l ∉ T) :
    segment l T ↔ segment (l + 2) T := by
  constructor
  · rintro ⟨hN, hmin, h⟩
    have hnext : PWAt a (l + 1) ∉ T := by
      intro hn
      have he := h l (l + 1) le_rfl (by omega) (by omega) (Or.inl rfl) hn
        (fun z hz hz' => by rwa [show z = l by omega])
      omega
    refine ⟨hN, ?_, ?_⟩
    · intro e he
      have hlow := hmin e he
      have hn : e.val ≠ l := by
        intro eq
        exact ht ((show e = PWAt a l from Fin.ext (eq.trans (at_val hl.le).symm)) ▸ he)
      have hn' : e.val ≠ l + 1 := by
        intro eq
        exact hnext ((show e = PWAt a (l + 1) from
          Fin.ext (eq.trans (at_val (by omega)).symm)) ▸ he)
      omega
    · intro i j hi hij hj hp he habs
      rcases hp with rfl | hp
      · have empty (z : ℕ) (hz : l ≤ z) (hz' : z < j) : PWAt a z ∉ T := by
          by_cases h0 : z = l
          · rwa [h0]
          by_cases h1 : z = l + 1
          · rwa [h1]
          exact habs z (by omega) hz'
        have := h l j le_rfl (by omega) hj (Or.inl rfl) he empty
        omega
      exact h i j (by omega) hij hj (Or.inr hp) he habs
  · intro hs
    refine ⟨hs.1, fun e he => le_trans (by omega : l ≤ l + 2) (hs.2.1 e he), ?_⟩
    intro i j hi hij hj hp he habs
    have hj' := segment_low hs hj he
    by_cases h0 : i = l
    · subst i
      have := hs.2.2 (l + 2) j le_rfl hj' hj (Or.inl rfl) he
        (fun z hz hz' => habs z (by omega) hz')
      omega
    have := segment_low hs (by omega : i - 1 ≤ 2 * a) (hp.resolve_left h0)
    exact hs.2.2 i j (by omega) hij hj (Or.inr (hp.resolve_left h0)) he habs

private lemma size_aux (n : ℕ) (hn : l + n = 2 * a) (h : segment l T) :
    T.card ≤ n + 1 ∧ T.card % 2 = (n + 1) % 2 := by
  induction n using Nat.strongRecOn generalizing l T with
  | ind n ih =>
    by_cases hend : l = 2 * a
    · have eq : T = {PWAt a (2 * a)} := by
        ext e
        rw [Finset.mem_singleton]
        constructor
        · intro he
          have := h.2.1 _ he
          have := e.isLt
          apply Fin.ext
          rw [at_val le_rfl]
          omega
        · rintro rfl
          exact h.1
      rw [eq, Finset.card_singleton]
      omega
    have hl : l < 2 * a := by omega
    by_cases ht : PWAt a l ∈ T
    · have h' := (segment_erase hl ht).mp h
      have hsize := ih (n - 1) (by omega) (l := l + 1) (by omega) h'
      rw [Finset.card_erase_of_mem ht] at hsize
      have := Finset.card_pos.mpr ⟨_, ht⟩
      omega
    · have h' := (segment_skip hl ht).mp h
      have := segment_low h' le_rfl h'.1
      have hsize := ih (n - 2) (by omega) (l := l + 2) (by omega) h'
      omega

private lemma segment_size (h : segment l T) :
    l + T.card ≤ 2 * a + 1 ∧ (l + T.card) % 2 = 1 := by
  have := segment_low h le_rfl h.1
  have hs := size_aux (2 * a - l) (l := l) (by omega) h
  omega

private noncomputable def choices (a l m : ℕ) : Finset (Finset (PWReader a)) := by
  classical
  exact Finset.univ.filter fun T => segment l T ∧ T.card = m + 1

private lemma mem_choices : T ∈ choices a l m ↔ segment l T ∧ T.card = m + 1 := by
  classical
  simp [choices]

-- The two disjoint cases are in bijection with the two smaller problems.
private lemma choice_step (hl : l < 2 * a) (m : ℕ) :
    (choices a l (m + 1)).card =
      (choices a (l + 1) m).card + (choices a (l + 2) (m + 1)).card := by
  have omitted {U : Finset (PWReader a)} {b : ℕ} (hb : l < b) (hu : segment b U) :
      PWAt a l ∉ U := fun hm => (not_le_of_gt hb) (segment_low hu hl.le hm)
  rw [← Finset.card_filter_add_card_filter_not (s := choices a l (m + 1))
    (fun U => PWAt a l ∈ U)]
  apply congrArg₂ Nat.add
  · refine Finset.card_bij' (fun U _ => U.erase (PWAt a l))
      (fun U _ => insert (PWAt a l) U) ?_ ?_ ?_ ?_
    · intro U hU
      obtain ⟨hU', ht⟩ := Finset.mem_filter.mp hU
      obtain ⟨hs, hc⟩ := mem_choices.mp hU'
      refine mem_choices.mpr ⟨(segment_erase hl ht).mp hs, ?_⟩
      rw [Finset.card_erase_of_mem ht, hc, Nat.add_one_sub_one]
    · intro U hU
      obtain ⟨hs, hc⟩ := mem_choices.mp hU
      have hnot := omitted (Nat.lt_succ_self l) hs
      have ht := Finset.mem_insert_self (PWAt a l) U
      refine Finset.mem_filter.mpr ⟨mem_choices.mpr ⟨(segment_erase hl ht).mpr ?_, ?_⟩, ht⟩
      · rwa [Finset.erase_insert hnot]
      rw [Finset.card_insert_of_notMem hnot, hc]
    · intro U hU
      exact Finset.insert_erase (Finset.mem_filter.mp hU).2
    · intro U hU
      exact Finset.erase_insert (omitted (Nat.lt_succ_self l) (mem_choices.mp hU).1)
  · apply congrArg Finset.card
    ext U
    rw [Finset.mem_filter, mem_choices, mem_choices]
    constructor
    · rintro ⟨⟨hs, hc⟩, ht⟩
      exact ⟨(segment_skip hl ht).mp hs, hc⟩
    · rintro ⟨hs, hc⟩
      have ht := omitted (by omega : l < l + 2) hs
      exact ⟨⟨(segment_skip hl ht).mpr hs, hc⟩, ht⟩

private lemma choice_zero (s : ℕ) (hs : l + 2 * s = 2 * a) :
    (choices a l 0).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨{PWAt a (2 * a)}, ?_⟩
  ext U
  rw [Finset.mem_singleton, mem_choices]
  constructor
  · rintro ⟨hu, hc⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
    rw [Finset.mem_singleton.mp hu.1]
  · rintro rfl
    refine ⟨⟨Finset.mem_singleton_self _, ?_, ?_⟩, Finset.card_singleton _⟩
    · intro e he
      rw [Finset.mem_singleton.mp he, at_val le_rfl]
      omega
    · intro i j hi hij hj hp he _
      have ej := congrArg Fin.val (Finset.mem_singleton.mp he)
      rw [at_val hj, at_val le_rfl] at ej
      rcases hp with rfl | hp
      · omega
      have ei := congrArg Fin.val (Finset.mem_singleton.mp hp)
      rw [at_val (show i - 1 ≤ 2 * a by omega), at_val le_rfl] at ei
      omega

-- There are s tiles: m selected singletons and s-m omitted pairs.
-- The arithmetic constraint also covers impossible sizes.
private lemma choice_count (s : ℕ) (hs : l + 2 * s = 2 * a + m) :
    (choices a l m).card = Nat.choose s m := by
  induction s generalizing l m with
  | zero =>
    cases m with
    | zero => exact (choice_zero 0 hs).trans (Nat.choose_zero_right 0).symm
    | succ m =>
      rw [Nat.choose_eq_zero_of_lt (Nat.succ_pos _), Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro U hu
      obtain ⟨h, hc⟩ := mem_choices.mp hu
      have := segment_size h
      omega
  | succ s ih =>
    cases m with
    | zero => exact (choice_zero (s + 1) hs).trans (Nat.choose_zero_right _).symm
    | succ m =>
      by_cases hl : l < 2 * a
      · rw [choice_step hl, Nat.choose_succ_succ, ih (l := l + 1) (m := m) (by omega),
          ih (l := l + 2) (m := m + 1) (by omega)]
      rw [Nat.choose_eq_zero_of_lt (by omega : s + 1 < m + 1), Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro U hu
      obtain ⟨h, hc⟩ := mem_choices.mp hu
      have := segment_size h
      omega

/-- Cut the cycle just after the mandatory last name. Every run of
omissions has even length and thus splits uniquely into pairs. Count
by the first tile, using Pascal's recurrence for the two cases. -/
theorem S_single_gaps_v1 : T_single_gaps := by
  intro a _ha
  constructor
  · intro T ht hg
    have := segment_size (segment_zero.mpr ⟨ht, hg⟩)
    omega
  intro t
  refine (Nat.subtype_card (choices a 0 (2 * t)) ?_).trans
    (choice_count (a + t) (by omega))
  intro T
  rw [mem_choices, segment_zero, and_assoc]

end ProtectiveWithdrawal.Cards
