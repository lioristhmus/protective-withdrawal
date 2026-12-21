module

public import ProtectiveWithdrawal.Cards.Theorems.T_winning_states

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private def wins (x : PWRecState) : Prop :=
  ∃ p : PWPolicy 7, PWCausal p ∧ ∀ a, PWLegal 5 Finset.univ a →
    (∀ t i, a t = some i → p a t ∈ PWAuth (PWOutside 7 2) i) ∧
    ∃ L : ℕ → PWRecState, L 0 = x ∧
      (∀ t, L (t + 1) = PWRecStep (L t) (p a t)) ∧ ∀ t i, L t i ≤ 6

-- Retain exactly the first n rounds of h.
private def splice (h : PWStream 7) (n : ℕ) (a : PWStream 7) : PWStream 7 :=
  fun t => if t < n then h t else a (t - n)

private lemma splice_tail (h : PWStream 7) (n : ℕ) (a : PWStream 7) (t : ℕ) :
    splice h n a (n + t) = a t := by
  simp [splice]

private lemma splice_legal (h : PWStream 7) (n : ℕ) (hh : PWLegal 5 Finset.univ h)
    (ready : ∀ s < n, h s ≠ none → s + 5 ≤ n)
    (a : PWStream 7) (ha : PWLegal 5 Finset.univ a) :
    PWLegal 5 Finset.univ (splice h n a) := by
  refine ⟨fun _ i _ => Finset.mem_univ i, ?_⟩
  intro s t hst hs ht
  by_cases first : s < n
  · rw [splice, ite_eq_left first] at hs
    by_cases second : t < n
    · rw [splice, ite_eq_left second] at ht
      exact hh.2 s t hst hs ht
    · exact le_trans (ready s first hs) (le_of_not_gt second)
  · have second : ¬ t < n := by omega
    rw [splice, ite_eq_right first] at hs
    rw [splice, ite_eq_right second] at ht
    have gap := ha.2 (s - n) (t - n) (by omega) hs ht
    omega

-- The policy after the common history is defined even on illegal tails.
private def resumeAt (p : PWPolicy 7) (h : PWStream 7) (n : ℕ) : PWPolicy 7 :=
  fun a t => p (splice h n a) (n + t)

private lemma resume_causal (p : PWPolicy 7) (hp : PWCausal p) (h : PWStream 7)
    (n : ℕ) : PWCausal (resumeAt p h n) := by
  intro a b t agree
  apply hp (splice h n a) (splice h n b) (n + t)
  intro s hs
  unfold splice
  split
  · rfl
  · exact agree (s - n) (by omega)

-- The state at the cut is independent of the entire future stream,
-- even when the first round after the cut brings a new request.
private lemma checkpoint (x : PWRecState) (hx : wins x)
    (h : PWStream 7) (n : ℕ) (hh : PWLegal 5 Finset.univ h)
    (ready : ∀ s < n, h s ≠ none → s + 5 ≤ n) :
    ∃ (e : ℕ → PWReader 7) (L : ℕ → PWRecState),
      (∀ t i, h t = some i → e t ∈ PWAuth (PWOutside 7 2) i) ∧
      L 0 = x ∧ (∀ t, L (t + 1) = PWRecStep (L t) (e t)) ∧
      (∀ t i, L t i ≤ 6) ∧ wins (L n) := by
  obtain ⟨p, causal, hp⟩ := hx
  obtain ⟨auth, L, init, step, bound⟩ := hp h hh
  refine ⟨p h, L, auth, init, step, bound, resumeAt p h n, resume_causal p causal h n, ?_⟩
  intro a ha
  obtain ⟨auth', K, init', step', bound'⟩ :=
    hp (splice h n a) (splice_legal h n hh ready a ha)
  refine ⟨?_, fun t => K (n + t), ?_, fun t => step' (n + t), fun t => bound' (n + t)⟩
  · intro t i hi
    exact auth' (n + t) i ((splice_tail h n a t).trans hi)
  · have same (t : ℕ) (ht : t ≤ n) : K t = L t := by
      induction t with
      | zero => exact init'.trans init.symm
      | succ t ih =>
        have agree (s : ℕ) (hs : s ≤ t) : splice h n a s = h s := by
          rw [splice, ite_eq_left (show s < n by omega)]
        have equal := causal (splice h n a) h t agree
        exact (step' t).trans ((congrArg₂ PWRecStep (ih (by omega)) equal).trans (step t).symm)
    exact same n le_rfl

-- Each of the three outside names can be forced. The respective
-- requesters are 9, 1 and 4.
private lemma forceName (f : PWReader 7) (hf : f ∈ PWOutside 7 2) :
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

private lemma forceWork (i : PWReader 7) :
    ∃ f ∈ PWOutside 7 2, PWDist f i % 2 ≠ 1 := by
  have covers : ∀ j : PWReader 7, PWDist 4 j % 2 ≠ 1 ∨
      PWDist 9 j % 2 ≠ 1 ∨ PWDist 14 j % 2 ≠ 1 := by decide
  rcases covers i with h | h | h
  · exact ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, h⟩
  · exact ⟨9, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, h⟩
  · exact ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, h⟩

-- Every intermediate load is bounded by six, including the terminal one.
private lemma safeSegment (e : ℕ → PWReader 7) (L : ℕ → PWRecState)
    (step : ∀ t, L (t + 1) = PWRecStep (L t) (e t))
    (bound : ∀ t i, L t i ≤ 6) (t n : ℕ) :
    ∃ w : List (PWReader 7), w.length = n ∧ PWRecSafe (L t) w 6 ∧
      w.foldl PWRecStep (L t) = L (t + n) := by
  induction n generalizing t with
  | zero => exact ⟨[], rfl, bound t, rfl⟩
  | succ n ih =>
    obtain ⟨u, hu, safe, last⟩ := ih (t + 1)
    refine ⟨e t :: u, by simp [hu], ?_⟩
    rw [PWRecSafe, List.foldl_cons, ← step, show t + n.succ = t + 1 + n by omega]
    exact ⟨⟨bound t, safe⟩, last⟩

private lemma responseWord (x : PWRecState) (hx : wins x)
    (f : PWReader 7) (hf : f ∈ PWOutside 7 2) :
    ∃ u : List (PWReader 7), u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧
      wins ((f :: u).foldl PWRecStep x) := by
  obtain ⟨j, forced⟩ := forceName f hf
  let h : PWStream 7 := fun t => if t = 0 then some j else none
  have onlyAtZero (s : ℕ) (hs : h s ≠ none) : s = 0 := by
    by_contra hn
    exact hs (by simp [h, hn])
  have legal : PWLegal 5 Finset.univ h := by
    refine ⟨fun _ i _ => Finset.mem_univ i, ?_⟩
    intro s t hst _ ht
    have := onlyAtZero t ht
    omega
  have ready (s : ℕ) (_hs : s < 5) (hr : h s ≠ none) : s + 5 ≤ 5 := by
    have := onlyAtZero s hr
    omega
  obtain ⟨e, L, auth, init, step, bound, win⟩ := checkpoint x hx h 5 legal ready
  have first := forced _ (auth 0 j rfl)
  obtain ⟨u, hu, safe, last⟩ := safeSegment e L step bound 1 4
  have cut : L 1 = PWRecStep x f := by
    exact (step 0).trans (congrArg₂ PWRecStep init first)
  have initial : ∀ i, x i ≤ 6 := init ▸ bound 0
  refine ⟨u, hu, ?_⟩
  rw [PWRecSafe, List.foldl_cons, ← cut, last]
  exact ⟨⟨initial, safe⟩, win⟩

private lemma quietReply (x : PWRecState) (hx : wins x) :
    ∃ e, wins (PWRecStep x e) := by
  obtain ⟨e, L, _, init, step, _, win⟩ :=
    checkpoint x hx (fun _ => none) 1 (by simp [PWLegal]) (by simp)
  have cut : L 1 = PWRecStep x (e 0) := (step 0).trans (by rw [init])
  exact ⟨e 0, cut ▸ win⟩

private lemma startBound (x : PWRecState) (hx : wins x) : ∀ i, x i ≤ 4 := by
  intro i
  obtain ⟨f, hf, work⟩ := forceWork i
  obtain ⟨u, _, hs, _⟩ := responseWord x hx f hf
  have next : PWRecStep x f i ≤ 6 := by
    cases u with
    | nil => exact hs.2 i
    | cons e w => exact hs.2.1 i
  rw [PWRecStep, ite_eq_right work] at next
  omega

private abbrev Region := PWRecState → Prop

private def containsWins (S : Region) : Prop := ∀ x, wins x → S x

private lemma iterateWins (F : Region → Region)
    (preserve : ∀ S, containsWins S → containsWins (F S))
    {S : Region} (base : containsWins S) (n : ℕ) : containsWins (F^[n] S) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact preserve _ ih

/-- Splice every legal tail after a quiet round or after a request with
four quiet rounds. Causality fixes the state before the new tail starts.
The resulting inclusion propagates through both sequences of iterates. -/
theorem S_winning_states_v1 : T_winning_states := by
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : Region) (x : PWRecState) => X x ∧ ∃ e, S (PWRecStep x e)
  let full := fun (S : Region) (x : PWRecState) =>
    Q S x ∧ ∀ f ∈ PWOutside 7 2, ∃ u : List (PWReader 7),
      u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧ S ((f :: u).foldl PWRecStep x)
  have base : containsWins X := startBound
  have quiet (S : Region) (hs : containsWins S) : containsWins (Q S) := by
    intro x hx
    obtain ⟨e, he⟩ := quietReply x hx
    exact ⟨base x hx, e, hs _ he⟩
  have step (S : Region) (hs : containsWins S) : containsWins (full S) := by
    intro x hx
    refine ⟨quiet S hs x hx, ?_⟩
    intro f hf
    obtain ⟨u, hu, safe, final⟩ := responseWord x hx f hf
    exact ⟨u, hu, safe, hs _ final⟩
  have warm := iterateWins Q quiet base
  exact ⟨base, fun S hs => ⟨step S hs, fun _ h => h.1⟩, warm,
    iterateWins full step (warm 5)⟩

end ProtectiveWithdrawal.Cards
