module

public import ProtectiveWithdrawal.Cards.Theorems.T_coherence
public import ProtectiveWithdrawal.Cards.Theorems.T_cut_window
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {a : ℕ}

private lemma leastOffer (F : Fin a → Prop) (h : ∃ i, F i) :
    ∃ i, F i ∧ ∀ j, F j → i ≤ j := by
  classical
  let s := Finset.univ.filter F
  have mem (i : Fin a) : i ∈ s ↔ F i := by simp [s]
  obtain ⟨j, hj⟩ := h
  have hs : s.Nonempty := ⟨j, (mem j).mpr hj⟩
  exact ⟨s.min' hs, (mem _).mp (s.min'_mem hs), fun i hi => s.min'_le i ((mem i).mpr hi)⟩

private lemma greatestOffer (F : Fin a → Prop) (h : ∃ i, F i) :
    ∃ i, F i ∧ ∀ j, F j → j ≤ i := by
  classical
  let s := Finset.univ.filter F
  have mem (i : Fin a) : i ∈ s ↔ F i := by simp [s]
  obtain ⟨j, hj⟩ := h
  have hs : s.Nonempty := ⟨j, (mem j).mpr hj⟩
  exact ⟨s.max' hs, (mem _).mp (s.max'_mem hs), fun i hi => s.le_max' i ((mem i).mpr hi)⟩

-- P and Q bound all offers of their respective parities. L and U bound
-- the second and first members, respectively, of every ordered pair.
private def bestRow (E O : Fin a → Prop) (b : Fin 4 → Fin a) : Prop :=
  E (b 0) ∧ O (b 1) ∧ E (b 2) ∧ O (b 3) ∧ b 0 ≤ b 1 ∧ b 2 ≤ b 3 ∧
    (∀ e, E e → b 0 ≤ e) ∧ (∀ o, O o → o ≤ b 3) ∧
    (∀ e o, E e → O o → e ≤ o → b 1 ≤ o) ∧
    (∀ e o, E e → O o → e ≤ o → e ≤ b 2)

private lemma getRow (E O : Fin a → Prop) (h : ∃ e o, E e ∧ O o ∧ e ≤ o) :
    ∃ b, bestRow E O b := by
  obtain ⟨e, o, he, ho, heo⟩ := h
  obtain ⟨p, hp, hmin⟩ := leastOffer E ⟨e, he⟩
  obtain ⟨q, hq, hmax⟩ := greatestOffer O ⟨o, ho⟩
  have hpq := (hmin e he).trans (heo.trans (hmax o ho))
  obtain ⟨l, ⟨hl, hpl⟩, hleft⟩ := leastOffer (fun j => O j ∧ p ≤ j) ⟨q, hq, hpq⟩
  obtain ⟨u, ⟨hu, huq⟩, hright⟩ := greatestOffer (fun j => E j ∧ j ≤ q) ⟨p, hp, hpq⟩
  refine ⟨fun i => if i = 0 then p else if i = 1 then l else if i = 2 then u else q,
    hp, hl, hu, hq, hpl, huq, hmin, hmax, ?_, ?_⟩
  · exact fun i j hi hj hij => hleft j ⟨hj, (hmin i hi).trans hij⟩
  · exact fun i j hi hj hij => hright i ⟨hi, hij.trans (hmax j hj)⟩

-- Cut at the next P and just after the current Q to force the two
-- comparisons. Conversely, these bounds split every cut into three cases.
theorem S_coherence_v1 (cuts : T_cut_window) : T_coherence := by
  intro k a r hk ha hr hodd hn A
  refine (cuts k a r hk ha hr hodd hn A).trans ?_
  let E := fun t : Fin r => fun j : Fin a => PWSlot k a t.val j.val 0 ∈ A
  let O := fun t : Fin r => fun j : Fin a => PWSlot k a t.val j.val 1 ∈ A
  constructor
  · intro hcut
    have hex (t : Fin r) : ∃ b, bestRow (E t) (O t) b := by
      apply getRow
      rcases hcut t 0 (by omega) with ⟨e, o, he, ho, _, heo⟩ |
        ⟨e, o, _, _, _, h⟩ | ⟨_, e, _, h⟩
      · exact ⟨e, o, he, ho, heo⟩
      · omega
      · omega
    let c : PWPlan a r := fun v => (hex v.1).choose v.2
    have rows (t : Fin r) : bestRow (E t) (O t) (fun i => c (t, i)) := (hex t).choose_spec
    refine ⟨c, ?_, ?_⟩
    · intro t
      obtain ⟨_, hl, hu, _, hpl, huq, hmin, hmax, _, hright⟩ := rows t
      obtain ⟨_, _, _, _, _, _, hmin', _, hleft', _⟩ := rows (PWNext t)
      refine ⟨hmin _ hu, hmax _ hl, hpl, huq, ?_, ?_⟩
      · rcases hcut t (2 * (c (PWNext t, 0)).val) (by omega) with
          ⟨e, o, he, ho, h, heo⟩ | ⟨e, o, he, _, heo, h⟩ | ⟨_, e, he, h⟩
        · exact le_trans (by omega : c (PWNext t, 0) ≤ e) (hright e o he ho heo)
        · have : c (PWNext t, 0) ≤ e := hmin' e he
          omega
        · have : c (PWNext t, 0) ≤ e := hmin' e he
          omega
      · rcases hcut t (2 * (c (t, 3)).val + 2) (by omega) with
          ⟨e, o, _, ho, h, heo⟩ | ⟨e, o, he, ho, heo, h⟩ | ⟨⟨o, ho, h⟩, _⟩
        · have : o ≤ c (t, 3) := hmax o ho
          omega
        · exact le_trans (hleft' e o he ho heo) (by omega : o ≤ c (t, 3))
        · have : o ≤ c (t, 3) := hmax o ho
          omega
    · intro x hx
      obtain ⟨⟨t, i⟩, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp, hl, hu, hq, _⟩ := rows t
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl | rfl
      · exact hp
      · exact hl
      · change PWSlot k a t.val (c (t, 2)).val ((2 : Fin 4).val % 2) ∈ A
        rw [show (2 : Fin 4).val % 2 = 0 by decide]
        exact hu
      · change PWSlot k a t.val (c (t, 3)).val ((3 : Fin 4).val % 2) ∈ A
        rw [show (3 : Fin 4).val % 2 = 1 by decide]
        exact hq
  · rintro ⟨c, hc, hsub⟩ t u _
    have mem (s : Fin r) (i : Fin 4) :
        PWSlot k a s.val (c (s, i)).val (i.val % 2) ∈ A :=
      hsub (Finset.mem_image.mpr ⟨(s, i), Finset.mem_univ _, rfl⟩)
    obtain ⟨_, _, _, huq, hpu, hlq⟩ := hc t
    have hpl := (hc (PWNext t)).2.2.1
    by_cases h : u ≤ 2 * (c (t, 2)).val
    · exact Or.inl ⟨_, _, mem t 2, mem t 3, h, huq⟩
    by_cases h' : 2 * (c (PWNext t, 1)).val + 1 < u
    · exact Or.inr (Or.inl ⟨_, _, mem (PWNext t) 0, mem (PWNext t) 1, hpl, h'⟩)
    · exact Or.inr (Or.inr ⟨⟨c (t, 3), mem t 3, by omega⟩,
        ⟨c (PWNext t, 0), mem (PWNext t) 0, by omega⟩⟩)

end ProtectiveWithdrawal.Cards
