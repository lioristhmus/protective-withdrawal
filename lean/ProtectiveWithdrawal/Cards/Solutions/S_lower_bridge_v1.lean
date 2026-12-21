module

public import ProtectiveWithdrawal.Cards.Theorems.T_lower_bridge
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- Before round t only the first t holders have affected the load.
private def scaled (e : ℕ → PWReader 7) : ℕ → PWRecState
  | 0 => 0
  | t + 1 => PWRecStep (scaled e t) (e t)

private lemma recoveryScale (n : ℕ) :
    max 0 (7 / 2 * (n : ℝ) - 21 / 2) = 7 / 2 * ((n - 3 : ℕ) : ℝ) := by
  by_cases h : 3 ≤ n
  · have hn : (3 : ℝ) ≤ n := by exact_mod_cast h
    rw [max_eq_right (by linarith only [hn] : (0 : ℝ) ≤ 7 / 2 * n - 21 / 2),
      Nat.cast_sub h]
    norm_num
    linarith
  · have hn : (n : ℝ) ≤ 3 := by exact_mod_cast (le_of_not_ge h)
    rw [max_eq_left (by linarith only [hn] : (7 : ℝ) / 2 * n - 21 / 2 ≤ 0),
      Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    norm_num

private lemma scaledBound (e : ℕ → PWReader 7) (B : ℝ) (hB : B < 49 / 2)
    (X : ℕ → PWReader 7 → ℝ) (init : ∀ i, X 0 i = 0)
    (update : ∀ t i, X (t + 1) i =
      if PWDist (e t) i % 2 = 1 then max 0 (X t i - 21 / 2) else X t i + 7)
    (bound : ∀ t i, X t i ≤ B) : ∀ t i, scaled e t i ≤ 6 := by
  have repr (t : ℕ) (i : PWReader 7) : X t i = 7 / 2 * (scaled e t i : ℝ) := by
    induction t with
    | zero => simp [scaled, init]
    | succ t ih =>
      rw [update, ih, scaled, PWRecStep]
      by_cases h : PWDist (e t) i % 2 = 1
      · rw [ite_eq_left h, ite_eq_left h, recoveryScale]
      · rw [ite_eq_right h, ite_eq_right h, Nat.cast_add]
        norm_num
        linarith
  intro t i
  have h := (bound t i).trans_lt hB
  rw [repr] at h
  have hlt : (scaled e t i : ℝ) < 7 := by linarith only [h]
  have : scaled e t i < 7 := by exact_mod_cast hlt
  omega

private lemma samePast (p : PWPolicy 7) (causal : PWCausal p)
    (a b : PWStream 7) (t : ℕ) (h : ∀ r < t, a r = b r) :
    scaled (p a) t = scaled (p b) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [scaled, scaled, ih (fun r hr => h r (by omega)),
      causal a b t (fun r hr => h r (by omega))]

-- Histories are represented by full legal streams with a quiet tail.
-- The last request, if present, was at least five rounds ago.
private def ready (a : PWStream 7) (t : ℕ) : Prop :=
  PWLegal 5 Finset.univ a ∧ ∀ s, a s ≠ none → s + 5 ≤ t

private lemma insertRequest (a : PWStream 7) (t : ℕ) (ha : ready a t)
    (j : PWReader 7) :
    ∃ b : PWStream 7, ready b (t + 5) ∧ (∀ s < t, a s = b s) ∧ b t = some j := by
  let b : PWStream 7 := fun s => if s = t then some j else a s
  have occurs (s : ℕ) (hs : b s ≠ none) : s = t ∨ a s ≠ none := by
    by_cases h : s = t
    · exact Or.inl h
    · exact Or.inr (by simpa [b, h] using hs)
  have last (s : ℕ) (hs : b s ≠ none) : s ≤ t := by
    rcases occurs s hs with rfl | hr
    · exact le_rfl
    · exact le_trans (Nat.le_add_right _ _) (ha.2 s hr)
  refine ⟨b, ⟨⟨fun _ i _ => Finset.mem_univ i, ?_⟩, ?_⟩, ?_, by simp [b]⟩
  · intro s r hsr hs hr
    have before := lt_of_lt_of_le hsr (last r hr)
    have old := (occurs s hs).resolve_left before.ne
    rcases occurs r hr with rfl | old'
    · exact ha.2 s old
    · exact ha.1.2 s r hsr old old'
  · exact fun s hs => Nat.add_le_add_right (last s hs) 5
  · intro s hs
    simp [b, hs.ne]

-- The three singleton authorization lists are witnessed by readers
-- 9, 1 and 4, respectively.
private lemma forceHolder (f : PWReader 7) (hf : f ∈ PWOutside 7 2) :
    ∃ j, ∀ e ∈ PWAuth (PWOutside 7 2) j, e = f := by
  have casesF : ∀ e : PWReader 7, e.val % 5 = 4 → e = 4 ∨ e = 9 ∨ e = 14 := by
    decide
  rcases casesF f (Finset.mem_filter.mp hf).2 with rfl | rfl | rfl
  · refine ⟨9, ?_⟩
    simp only [PWAuth, PWOutside, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  · refine ⟨1, ?_⟩
    simp only [PWAuth, PWOutside, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  · refine ⟨4, ?_⟩
    simp only [PWAuth, PWOutside, Finset.mem_filter, Finset.mem_univ, true_and]
    decide

private lemma forcedWork (i : PWReader 7) :
    ∃ f ∈ PWOutside 7 2, PWDist f i % 2 ≠ 1 := by
  have covers : ∀ j : PWReader 7, PWDist 4 j % 2 ≠ 1 ∨
      PWDist 9 j % 2 ≠ 1 ∨ PWDist 14 j % 2 ≠ 1 := by decide
  rcases covers i with h | h | h
  · exact ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, h⟩
  · exact ⟨9, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, h⟩
  · exact ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, h⟩

-- Retain every intermediate bound, including the last state.
private lemma segment (e : ℕ → PWReader 7) (h : ∀ t i, scaled e t i ≤ 6)
    (t n : ℕ) :
    ∃ w : List (PWReader 7), w.length = n ∧ PWRecSafe (scaled e t) w 6 ∧
      w.foldl PWRecStep (scaled e t) = scaled e (t + n) := by
  induction n generalizing t with
  | zero => exact ⟨[], rfl, h t, rfl⟩
  | succ n ih =>
    obtain ⟨w, hw, safe, hend⟩ := ih (t + 1)
    refine ⟨e t :: w, by simp [hw], ⟨h t, safe⟩, ?_⟩
    rw [show t + n.succ = t + 1 + n by omega]
    exact hend

/-- Take all states reached just before a permitted request. Quiet
continuation and each of the three forced continuations use the same
causal policy. A five-round response need only respect six inside it. -/
theorem S_lower_bridge_v1 : T_lower_bridge := by
  intro B hB hF
  obtain ⟨p, causal, hp⟩ := hF
  have bound (a : PWStream 7) (ha : PWLegal 5 Finset.univ a) :
      ∀ t i, scaled (p a) t i ≤ 6 := by
    obtain ⟨X, init, update, safe⟩ := (hp a ha).2
    exact scaledBound _ B hB X init update safe
  let W : PWRecState → Prop := fun x =>
    ∃ (a : PWStream 7) (t : ℕ), ready a t ∧ scaled (p a) t = x
  refine ⟨W, ?_, ?_⟩
  · refine ⟨fun _ => none, 0, ?_, rfl⟩
    simp [ready, PWLegal]
  rintro _ ⟨a, t, ha, rfl⟩
  have response (f : PWReader 7) (hf : f ∈ PWOutside 7 2) :
      ∃ u : List (PWReader 7), u.length = 4 ∧ PWRecSafe (scaled (p a) t) (f :: u) 6 ∧
        W ((f :: u).foldl PWRecStep (scaled (p a) t)) := by
    obtain ⟨j, force⟩ := forceHolder f hf
    obtain ⟨b, hb, agree, request⟩ := insertRequest a t ha j
    have first := force _ ((hp b hb.1).1 t j request)
    have safe := bound b hb.1
    obtain ⟨u, hu, hs, hend⟩ := segment (p b) safe (t + 1) 4
    rw [samePast p causal a b t agree, ← first]
    exact ⟨u, hu, ⟨safe t, hs⟩, b, t + 5, hb, hend.symm⟩
  refine ⟨?_, ?_, response⟩
  · intro i
    obtain ⟨f, hf, work⟩ := forcedWork i
    obtain ⟨u, _, hs, _⟩ := response f hf
    have next : PWRecStep (scaled (p a) t) f i ≤ 6 := by
      cases u with
      | nil => exact hs.2 i
      | cons e w => exact hs.2.1 i
    rw [PWRecStep, ite_eq_right work] at next
    omega
  · exact ⟨p a t, a, t + 1, ⟨ha.1, fun s hs => Nat.le_succ_of_le (ha.2 s hs)⟩, rfl⟩

end ProtectiveWithdrawal.Cards
