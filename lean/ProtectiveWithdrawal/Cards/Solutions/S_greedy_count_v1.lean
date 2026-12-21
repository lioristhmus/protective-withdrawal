module

public import ProtectiveWithdrawal.Cards.Theorems.T_greedy_count
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {n : ℕ}

-- Tie breaking uses the least index among the least-used candidates.
private def minimizers (s : Finset (Fin (n + 1))) (N : Fin (n + 1) → ℕ) :=
  s.filter fun e => ∀ f ∈ s, N e ≤ N f

private def pick (s : Finset (Fin (n + 1))) (N : Fin (n + 1) → ℕ) : Fin (n + 1) :=
  if h : (minimizers s N).Nonempty then (minimizers s N).min' h else 0

private lemma pick_spec (s : Finset (Fin (n + 1))) (N : Fin (n + 1) → ℕ)
    (hs : s.Nonempty) :
    pick s N ∈ s ∧ ∀ f ∈ s, N (pick s N) ≤ N f := by
  have h : (minimizers s N).Nonempty := by
    obtain ⟨e, he, hmin⟩ := s.exists_min_image N hs
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hmin⟩⟩
  rw [pick, dite_eq_left h]
  exact Finset.mem_filter.mp ((minimizers s N).min'_mem h)

private def candidates (A : Fin (n + 1) → Finset (Fin (n + 1))) :
    Option (Fin (n + 1)) → Finset (Fin (n + 1))
  | none => Finset.univ
  | some i => A i

private def bump (N : Fin (n + 1) → ℕ) (e f : Fin (n + 1)) :=
  N f + (if e = f then 1 else 0)

private def counts (A : Fin (n + 1) → Finset (Fin (n + 1)))
    (a : ℕ → Option (Fin (n + 1))) : ℕ → Fin (n + 1) → ℕ
  | 0 => fun _ => 0
  | t + 1 => bump (counts A a t) (pick (candidates A (a t)) (counts A a t))

private lemma counts_agree (A : Fin (n + 1) → Finset (Fin (n + 1)))
    (a b : ℕ → Option (Fin (n + 1))) (t : ℕ)
    (h : ∀ s < t, a s = b s) : counts A a t = counts A b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [counts, counts, ih (fun s hs => h s (by omega)), h t (by omega)]

private def layer (N : Fin (n + 1) → ℕ) (m : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun e => N e = m

private lemma in_layer {N : Fin (n + 1) → ℕ} {m : ℕ} {e : Fin (n + 1)} :
    e ∈ layer N m ↔ N e = m := by
  simp [layer]

-- r = g - 1, c is the minimum required number of eligible names, and d
-- is the number of ordinary turns still guaranteed before another request.
private def balanced (c r d : ℕ) (N : Fin (n + 1) → ℕ) : Prop :=
  ∃ m : ℕ, (layer N m).Nonempty ∧ (∀ e, m ≤ N e ∧ N e ≤ m + 2) ∧
    ((layer N (m + 2)).Nonempty →
      (layer N m).card + r * (layer N (m + 2)).card ≤ r * c + d)

-- An ordinary turn, or a request selecting a global minimum, removes
-- one minimum. If it was the last, the new upper layer is empty.
private lemma raise_low {N : Fin (n + 1) → ℕ} {e : Fin (n + 1)} {c r d m d' : ℕ}
    (hb : ∀ f, m ≤ N f ∧ N f ≤ m + 2)
    (hp : (layer N (m + 2)).Nonempty →
      (layer N m).card + r * (layer N (m + 2)).card ≤ r * c + d)
    (he : N e = m) (hd : d ≤ d' + 1) : balanced c r d' (bump N e) := by
  have hb' (f) : m ≤ bump N e f ∧ bump N e f ≤ m + 2 := by
    have := hb f
    by_cases h : e = f
    · subst f
      simp [bump, he]
    · simpa [bump, h] using this
  by_cases hl : (layer (bump N e) m).Nonempty
  · refine ⟨m, hl, hb', ?_⟩
    have hL : layer (bump N e) m = (layer N m).erase e := by
      ext f
      by_cases h : e = f
      · subst f
        simp [in_layer, bump, he]
      · simp [in_layer, bump, h, Ne.symm h]
    have hH : layer (bump N e) (m + 2) = layer N (m + 2) := by
      ext f
      by_cases h : e = f
      · subst f
        simp [in_layer, bump, he]
      · simp [in_layer, bump, h]
    rw [hL, hH]
    intro hh
    have := hp hh
    have hcard := Finset.card_erase_add_one (in_layer.mpr he)
    omega
  · refine ⟨m + 1, ⟨e, in_layer.mpr (by simp [bump, he])⟩, ?_, ?_⟩
    · intro f
      have hn : bump N e f ≠ m := fun h => hl ⟨f, in_layer.mpr h⟩
      have := hb' f
      omega
    · rintro ⟨f, hf⟩
      have := in_layer.mp hf
      have hu := hb' f
      omega

-- A request selecting a non-minimum cannot select from the upper layer:
-- that would put at least c names there while a minimum still exists.
private lemma raise_other {N : Fin (n + 1) → ℕ} {e : Fin (n + 1)} {c r m : ℕ}
    (hn : n + 1 ≤ r * c + c)
    (hl : (layer N m).Nonempty)
    (hb : ∀ f, m ≤ N f ∧ N f ≤ m + 2)
    (hp : (layer N (m + 2)).Nonempty →
      (layer N m).card + r * (layer N (m + 2)).card ≤ r * c + 0)
    (s : Finset (Fin (n + 1))) (hs : c ≤ s.card)
    (hmin : ∀ f ∈ s, N e ≤ N f) (he : N e ≠ m) :
    balanced c r r (bump N e) := by
  have hmid : N e = m + 1 := by
    have he' := hb e
    by_contra h
    have ht : N e = m + 2 := by omega
    have hsub : s ⊆ layer N (m + 2) := by
      intro f hf
      apply in_layer.mpr
      have hge := hmin f hf
      have hle := (hb f).2
      omega
    have hcc := Nat.mul_le_mul_left r (hs.trans (Finset.card_le_card hsub))
    have hpos := hl.card_pos
    have := hp ⟨e, in_layer.mpr ht⟩
    omega
  have hL : layer (bump N e) m = layer N m := by
    ext f
    by_cases h : e = f
    · subst f
      simp [in_layer, bump, hmid]
      omega
    · simp [in_layer, bump, h]
  have hH : layer (bump N e) (m + 2) = insert e (layer N (m + 2)) := by
    ext f
    by_cases h : e = f
    · subst f
      simp [in_layer, bump, hmid]
    · simp [in_layer, bump, h, Ne.symm h]
  refine ⟨m, by rw [hL]; exact hl, ?_, ?_⟩
  · intro f
    by_cases h : e = f
    · subst f
      simp [bump, hmid]
      omega
    · simpa [bump, h] using hb f
  · intro _
    have hne : e ∉ layer N (m + 2) := by simp [in_layer, hmid]
    rw [hL, hH, Finset.card_insert_of_notMem hne, Nat.mul_succ, ← Nat.add_assoc]
    apply Nat.add_le_add_right
    by_cases hh : (layer N (m + 2)).Nonempty
    · exact hp hh
    · have hdis : Disjoint (layer N m) s := by
        apply Finset.disjoint_left.mpr
        intro f hf hfs
        have := in_layer.mp hf
        have hge := hmin f hfs
        omega
      have hsum := card_finset_fin_le (layer N m ∪ s)
      rw [Finset.card_union_of_disjoint hdis] at hsum
      rw [Finset.not_nonempty_iff_eq_empty.mp hh, Finset.card_empty, Nat.mul_zero]
      omega

private lemma counts_balanced {c r : ℕ}
    (hn : n + 1 ≤ r * c + c) (hc : 0 < c)
    (A : Fin (n + 1) → Finset (Fin (n + 1))) (a : ℕ → Option (Fin (n + 1)))
    (hs : ∀ t i, a t = some i → c ≤ (A i).card)
    (hgap : ∀ s t, s < t → a s ≠ none → a t ≠ none → s + (r + 1) ≤ t)
    (t : ℕ) : ∃ d : ℕ, balanced c r d (counts A a t) ∧
      ∀ u, t ≤ u → a u ≠ none → t + d ≤ u := by
  induction t with
  | zero =>
    refine ⟨0, ⟨0, ⟨0, in_layer.mpr rfl⟩, ?_, ?_⟩, fun _ h _ => h⟩
    · intro e
      simp [counts]
    · rintro ⟨e, he⟩
      simp [in_layer, counts] at he
  | succ t ih =>
    obtain ⟨d, ⟨m, hl, hb, hp⟩, hfree⟩ := ih
    rw [counts]
    cases ha : a t with
    | none =>
      refine ⟨d - 1, ?_, ?_⟩
      · obtain ⟨f, hf⟩ := hl
        have hm := in_layer.mp hf
        have hmin := (pick_spec Finset.univ (counts A a t) Finset.univ_nonempty).2
          f (Finset.mem_univ f)
        have hlow := (hb (pick Finset.univ (counts A a t))).1
        rw [candidates]
        exact raise_low hb hp (by omega) (by omega)
      · intro u hu hreq
        have := hfree u (by omega) hreq
        omega
    | some i =>
      have hreq : a t ≠ none := by simp [ha]
      have hd : d = 0 := by
        have := hfree t (Nat.le_refl t) hreq
        omega
      subst d
      refine ⟨r, ?_, ?_⟩
      · rw [candidates]
        by_cases he : counts A a t (pick (A i) (counts A a t)) = m
        · exact raise_low hb hp he (by omega)
        · have hsize := hs t i ha
          have hne := Finset.card_pos.mp (hc.trans_le hsize)
          exact raise_other hn hl hb hp (A i) hsize
            (pick_spec (A i) (counts A a t) hne).2 he
      · intro u hu hur
        have := hgap t u (by omega) hreq hur
        omega

/-- Choose a least-used candidate from today's set, breaking ties by
index. The layer bound prevents a third rise above a surviving minimum.
Counting only past selections makes the policy causal on all streams. -/
theorem S_greedy_count_v1 : T_greedy_count := by
  unfold T_greedy_count
  intro k g R A _hk hg Stream legal hsize
  have hex : ∃ c : ℕ, 2 * k + 1 ≤ g * c := by
    refine ⟨2 * k + 1, ?_⟩
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 * k + 1) (show 1 ≤ g by omega)
  let c := Nat.find hex
  have hn : 2 * k + 1 ≤ g * c := Nat.find_spec hex
  have hc : 0 < c := by
    by_contra h
    have hz : c = 0 := by omega
    rw [hz, Nat.mul_zero] at hn
    omega
  let r := g - 1
  have hr : r + 1 = g := by omega
  have hnr : 2 * k + 1 ≤ r * c + c := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, hr]
    exact hn
  refine ⟨fun a t => pick (candidates A (a t)) (counts A a t), ?_, ?_⟩
  · intro a b t hab
    dsimp only
    rw [counts_agree A a b t (fun s hs => hab s hs.le), hab t (Nat.le_refl t)]
  · intro a ha
    have hs (t : ℕ) (i) (h : a t = some i) : c ≤ (A i).card :=
      Nat.find_min' hex (hsize i (ha.1 t i h))
    refine ⟨?_, counts A a, fun _ => rfl, fun _ _ => rfl, ?_⟩
    · intro t i hi
      dsimp only
      rw [hi, candidates]
      exact (pick_spec (A i) (counts A a t) (Finset.card_pos.mp (hc.trans_le (hs t i hi)))).1
    · intro t e f
      obtain ⟨_, ⟨_, _, hb, _⟩, _⟩ := counts_balanced hnr hc A a hs (by rw [hr]; exact ha.2) t
      exact (hb e).2.trans (Nat.add_le_add_right (hb f).1 2)

end ProtectiveWithdrawal.Cards
