module

public import ProtectiveWithdrawal.Cards.Theorems.T_upper_invariant

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private def envelope : PWRecState := fun i =>
  if i.val < 12 then (if i.val % 2 = 0 then 3 else 5)
  else if i.val = 12 then 2 else if i.val = 13 then 4 else 1

private lemma envelopeBound : ∀ i, envelope i ≤ 5 := by decide +kernel

-- A generator acts forward on readers and backward on holder labels.
-- The reflection i ↦ 10-i acts on labels by e ↦ 11-e.
private def turn (g : Bool) (i : PWReader 7) : PWReader 7 :=
  if g then PWAt 7 (25 - i.val) else PWAt 7 (i.val + 1)

private def back (g : Bool) (e : PWReader 7) : PWReader 7 :=
  if g then PWAt 7 (26 - e.val) else PWAt 7 (e.val + 14)

private lemma turnParity : ∀ g e i,
    PWDist (back g e) i % 2 = PWDist e (turn g i) % 2 := by
  decide +kernel

private lemma backOnto : ∀ g (f : PWReader 7), ∃ e, back g e = f := by
  decide +kernel

private def coord : List Bool → PWReader 7 → PWReader 7
  | [], i => i
  | g :: s, i => turn g (coord s i)

private def label : List Bool → PWReader 7 → PWReader 7
  | [], e => e
  | g :: s, e => label s (back g e)

private lemma parity (s : List Bool) (e i : PWReader 7) :
    PWDist (label s e) i % 2 = PWDist e (coord s i) % 2 := by
  induction s generalizing e with
  | nil => rfl
  | cons g s ih => exact (ih (back g e)).trans (turnParity g e (coord s i))

private lemma onto (s : List Bool) (f : PWReader 7) : ∃ e, label s e = f := by
  induction s with
  | nil => exact ⟨f, rfl⟩
  | cons g s ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨e, he⟩ := backOnto g a
    exact ⟨e, (congrArg (label s) he).trans ha⟩

-- The four continuation labels in the four rows of the table.
private def row (e : PWReader 7) : PWReader 7 × PWReader 7 × PWReader 7 × PWReader 7 :=
  if e.val < 4 then
    if e.val % 2 = 0 then (e + 1, e + 2, e + 3, e + 4)
    else (0, e + 1, e + 2, e + 3)
  else if e.val % 2 = 0 then (0, 3, 2, 1) else (4, 3, 2, 1)

private def tailRow (e : PWReader 7) : List (PWReader 7) :=
  [(row e).1, (row e).2.1, (row e).2.2.1, (row e).2.2.2]

private def finish (e : PWReader 7) : List Bool :=
  if e.val < 4 then [true] else []

private lemma ordinary : ∀ i, PWRecStep envelope 0 i ≤ envelope (turn false i) := by
  decide +kernel

-- Check each of the 225 holder/reader pairs, including every prefix.
private lemma table : ∀ e i,
    let x₁ := PWRecStep envelope e
    let x₂ := PWRecStep x₁ (row e).1
    let x₃ := PWRecStep x₂ (row e).2.1
    let x₄ := PWRecStep x₃ (row e).2.2.1
    let x₅ := PWRecStep x₄ (row e).2.2.2
    x₁ i ≤ 7 ∧ x₂ i ≤ 7 ∧ x₃ i ≤ 7 ∧ x₄ i ≤ 7 ∧ x₅ i ≤ 7 ∧
      x₅ i ≤ envelope (coord (finish e) i) := by
  decide +kernel

private lemma safeRow (e : PWReader 7) : PWRecSafe envelope (e :: tailRow e) 7 := by
  simp only [tailRow, PWRecSafe]
  exact ⟨fun i => Nat.le_trans (envelopeBound i) (by decide),
    fun i => (table e i).1, fun i => (table e i).2.1,
    fun i => (table e i).2.2.1, fun i => (table e i).2.2.2.1,
    fun i => (table e i).2.2.2.2.1⟩

private lemma stepBound (s : List Bool) (e : PWReader 7) (x y : PWRecState)
    (h : ∀ i, x i ≤ y (coord s i)) (i : PWReader 7) :
    PWRecStep x (label s e) i ≤ PWRecStep y e (coord s i) := by
  unfold PWRecStep
  rw [parity]
  split
  · exact Nat.sub_le_sub_right (h i) 3
  · exact Nat.add_le_add_right (h i) 2

private lemma transport (s : List Bool) (w : List (PWReader 7)) (x y : PWRecState)
    (h : ∀ i, x i ≤ y (coord s i)) (hw : PWRecSafe y w 7) :
    PWRecSafe x (w.map (label s)) 7 ∧
    ∀ i, (w.map (label s)).foldl PWRecStep x i ≤ w.foldl PWRecStep y (coord s i) := by
  induction w generalizing x y with
  | nil =>
    simp only [List.map_nil, List.foldl_nil, PWRecSafe] at hw ⊢
    exact ⟨fun i => Nat.le_trans (h i) (hw _), h⟩
  | cons e w ih =>
    simp only [List.map_cons, List.foldl_cons, PWRecSafe] at hw ⊢
    obtain ⟨safe, bound⟩ := ih _ _ (stepBound s e x y h) hw.2
    exact ⟨⟨fun i => Nat.le_trans (h i) (hw.1 _), safe⟩, bound⟩

private lemma coordAppend (t s : List Bool) (i : PWReader 7) :
    coord (t ++ s) i = coord t (coord s i) := by
  induction t with
  | nil => rfl
  | cons g t ih => exact congrArg (turn g) ih

/-- Use the downward closure of the dihedral orbit of the envelope.
Transport the ordinary step and the five-round rows by the two generators
and their compositions. Surjectivity lets the first label be prescribed. -/
theorem S_upper_invariant_v1 : T_upper_invariant := by
  let W (x : PWRecState) := ∃ s : List Bool, ∀ i, x i ≤ envelope (coord s i)
  refine ⟨W, ⟨[], fun _ => Nat.zero_le _⟩, ?_⟩
  intro x hx
  obtain ⟨s, h⟩ := hx
  refine ⟨fun i => Nat.le_trans (h i) (envelopeBound _), ?_, ?_⟩
  · exact ⟨label s 0, false :: s, fun i =>
      Nat.le_trans (stepBound s 0 x envelope h i) (ordinary (coord s i))⟩
  · intro f
    obtain ⟨e, rfl⟩ := onto s f
    obtain ⟨safe, bound⟩ := transport s (e :: tailRow e) x envelope h (safeRow e)
    refine ⟨(tailRow e).map (label s), rfl, safe, finish e ++ s, ?_⟩
    intro i
    rw [coordAppend]
    exact Nat.le_trans (bound i) (table e (coord s i)).2.2.2.2.2

end ProtectiveWithdrawal.Cards
