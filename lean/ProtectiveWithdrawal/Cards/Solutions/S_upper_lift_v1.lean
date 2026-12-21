module

public import ProtectiveWithdrawal.Cards.Theorems.T_upper_lift
public import ProtectiveWithdrawal.Cards.Theorems.T_upper_invariant
public import ProtectiveWithdrawal.Cards.Theorems.T_outside_count
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private abbrev Memory := PWRecState × List (PWReader 7)
private abbrev Plan := PWReader 7 × List (PWReader 7)
private abbrev Rule := Memory → Option (PWReader 7) → Plan

private def advance (m : Memory) (b : Plan) : Memory :=
  (PWRecStep m.1 b.1, b.2)

-- Every pending round is quiet, and the entire pending list is safe.
-- When the list runs out the state belongs to W again.
private def valid (W : PWRecState → Prop) (m : Memory) (a : PWStream 7) (t : ℕ) : Prop :=
  PWRecSafe m.1 m.2 7 ∧ W (m.2.foldl PWRecStep m.1) ∧
    ∀ s, t ≤ s → s < t + m.2.length → a s = none

private lemma currentBound {W : PWRecState → Prop} {m : Memory}
    {a : PWStream 7} {t : ℕ} (h : valid W m a t) : ∀ i, m.1 i ≤ 7 := by
  obtain ⟨x, u⟩ := m
  cases u with
  | nil => exact h.1
  | cons e u => exact h.1.1

-- The plan depends only on the memory and the present request. Its
-- guarantee holds simultaneously for all compatible legal streams.
private def good (W : PWRecState → Prop) (m : Memory) (r : Option (PWReader 7))
    (b : Plan) : Prop :=
  ∀ (a : PWStream 7) (t : ℕ), PWLegal 5 Finset.univ a → a t = r →
    valid W m a t → valid W (advance m b) a (t + 1) ∧
      ∀ i, a t = some i → b.1 ∈ PWAuth (PWOutside 7 2) i

private lemma planExists (W : PWRecState → Prop)
    (hw : ∀ x, W x →
      (∀ i, x i ≤ 5) ∧ (∃ e, W (PWRecStep x e)) ∧
      (∀ f : PWReader 7, ∃ u : List (PWReader 7),
        u.length = 4 ∧ PWRecSafe x (f :: u) 7 ∧ W ((f :: u).foldl PWRecStep x)))
    (auth : ∀ i, (PWAuth (PWOutside 7 2) i).Nonempty)
    (m : Memory) (r : Option (PWReader 7)) : ∃ b, good W m r b := by
  obtain ⟨x, u⟩ := m
  cases u with
  | cons e u =>
    refine ⟨(e, u), ?_⟩
    intro a t _ _ h
    have quiet : ∀ s, t ≤ s → s < t + (e :: u).length → a s = none := h.2.2
    rw [List.length_cons] at quiet
    refine ⟨⟨h.1.2, h.2.1, ?_⟩, ?_⟩
    · change ∀ s, t + 1 ≤ s → s < t + 1 + u.length → a s = none
      intro s hs hs'
      exact quiet s (by omega) (by omega)
    · intro i hi
      rw [quiet t le_rfl (by omega)] at hi
      contradiction
  | nil =>
    by_cases hx : W x
    · cases r with
      | none =>
        obtain ⟨e, he⟩ := (hw x hx).2.1
        refine ⟨(e, []), ?_⟩
        intro a t _ hr _
        refine ⟨⟨?_, he, ?_⟩, ?_⟩
        · exact fun i => ((hw _ he).1 i).trans (by decide)
        · intro s hs hs'
          exact (not_lt_of_ge hs hs').elim
        · intro i hi
          rw [hr] at hi
          contradiction
      | some i =>
        obtain ⟨f, hf⟩ := auth i
        obtain ⟨u, hl, hsafe, hend⟩ := (hw x hx).2.2 f
        refine ⟨(f, u), ?_⟩
        intro a t ha hr _
        refine ⟨⟨hsafe.2, hend, ?_⟩, ?_⟩
        · change ∀ s, t + 1 ≤ s → s < t + 1 + u.length → a s = none
          intro s hs hs'
          by_contra hn
          have sep := ha.2 t s hs (by simp [hr]) hn
          omega
        · intro j hj
          have hij : i = j := Option.some.inj (hr.symm.trans hj)
          subst j
          exact hf
    · refine ⟨(0, []), ?_⟩
      intro a t _ _ h
      exact (hx h.2.1).elim

private def memoryAt (f : Rule) (a : PWStream 7) : ℕ → Memory
  | 0 => (0, [])
  | t + 1 => advance (memoryAt f a t) (f (memoryAt f a t) (a t))

private def holder (f : Rule) : PWPolicy 7 :=
  fun a t => (f (memoryAt f a t) (a t)).1

private lemma causal (f : Rule) : PWCausal (holder f) := by
  intro a b t h
  have same (n : ℕ) (hn : n ≤ t) : memoryAt f a n = memoryAt f b n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [memoryAt, memoryAt, ih (by omega), h n (by omega)]
  unfold holder
  rw [same t le_rfl, h t le_rfl]

private noncomputable def realLoad (R : ℝ) (e : ℕ → PWReader 7) :
    ℕ → PWReader 7 → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun i =>
    if PWDist (e t) i % 2 = 1 then max 0 (realLoad R e t i - R) else realLoad R e t i + 7

private lemma recoveryBound (n : ℕ) (R y : ℝ) (hr : 21 / 2 ≤ R)
    (hy : y ≤ 7 / 2 * (n : ℝ)) :
    max 0 (y - R) ≤ 7 / 2 * ((n - 3 : ℕ) : ℝ) := by
  have hs : (n : ℝ) ≤ ((n - 3 : ℕ) : ℝ) + 3 := by
    exact_mod_cast (show n ≤ n - 3 + 3 by omega)
  have hn : (0 : ℝ) ≤ ((n - 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact max_le (by linarith only [hn]) (by linarith only [hs, hr, hy])

private lemma loadBound (R : ℝ) (hr : 21 / 2 ≤ R) (f : Rule) (a : PWStream 7)
    (t : ℕ) (i : PWReader 7) :
    realLoad R (holder f a) t i ≤ 7 / 2 * ((memoryAt f a t).1 i : ℝ) := by
  induction t with
  | zero => simp [realLoad, memoryAt]
  | succ t ih =>
    rw [realLoad, memoryAt]
    change _ ≤ 7 / 2 * (PWRecStep (memoryAt f a t).1 (holder f a t) i : ℝ)
    rw [PWRecStep]
    by_cases h : PWDist (holder f a t) i % 2 = 1
    · simp only [ite_eq_left h]
      exact recoveryBound _ R _ hr ih
    · simp only [ite_eq_right h, Nat.cast_add]
      norm_num
      linarith only [ih]

/-- Use a safe pending list between request dates. The scaled loads at
recovery 10.5 dominate the real loads under the same holder sequence. -/
theorem S_upper_lift_v1 (inv : T_upper_invariant) (count : T_outside_count) :
    T_upper_lift := by
  obtain ⟨W, h0, hw⟩ := inv
  have auth (i : PWReader 7) : (PWAuth (PWOutside 7 2) i).Nonempty := by
    have hc := (count 7 2 3 (by decide) (by decide) (by decide) rfl rfl).2.2 i
    exact Finset.card_pos.mp (by omega)
  let f : Rule := fun m r => (planExists W hw auth m r).choose
  have hf (m : Memory) (r : Option (PWReader 7)) : good W m r (f m r) :=
    (planExists W hw auth m r).choose_spec
  intro R hr
  refine ⟨holder f, causal f, ?_⟩
  intro a ha
  have hmem (t : ℕ) : valid W (memoryAt f a t) a t := by
    induction t with
    | zero =>
      refine ⟨?_, h0, ?_⟩
      · exact fun _ => Nat.zero_le _
      · intro s hs hs'
        exact (not_lt_of_ge hs hs').elim
    | succ t ih =>
      rw [memoryAt]
      exact (hf _ _ a t ha rfl ih).1
  refine ⟨fun t => (hf _ _ a t ha rfl (hmem t)).2, realLoad R (holder f a),
    fun _ => rfl, ?_, ?_⟩
  · intro t i
    rw [realLoad]
  · intro t i
    have hi : ((memoryAt f a t).1 i : ℝ) ≤ 7 := by
      exact_mod_cast currentBound (hmem t) i
    linarith only [hi, loadBound R hr f a t i]

end ProtectiveWithdrawal.Cards
