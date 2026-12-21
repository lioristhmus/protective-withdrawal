module

public import ProtectiveWithdrawal.Cards.Theorems.T_width
public import ProtectiveWithdrawal.Cards.Theorems.T_coherence
public import ProtectiveWithdrawal.Cards.Theorems.T_plan_count
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- Repeat P for U at a maximum of P and repeat Q for L at a minimum of Q.
-- Even when both changes occur in one block, P and Q stay fixed.
private lemma repeatExtremes {a r : ℕ} (k : ℕ) (hr : 3 ≤ r)
    (c : PWPlan a r) (hc : PWCoherent c) :
    ∃ d : PWPlan a r, PWCoherent d ∧ PWSelected k d ⊆ PWSelected k c ∧
      (∃ p, d (p, 0) = d (p, 2)) ∧ (∃ q, d (q, 1) = d (q, 3)) := by
  have hn : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (fun t => c (t, 0)) hn
  obtain ⟨q, _, hq⟩ := Finset.exists_min_image Finset.univ (fun t => c (t, 3)) hn
  let d : PWPlan a r := fun v =>
    if v.2 = 1 then (if v.1 = q then c (v.1, 3) else c (v.1, 1))
    else if v.2 = 2 then (if v.1 = p then c (v.1, 0) else c (v.1, 2))
    else c v
  have dl (t : Fin r) : d (t, 1) = if t = q then c (t, 3) else c (t, 1) := rfl
  have du (t : Fin r) : d (t, 2) = if t = p then c (t, 0) else c (t, 2) := rfl
  refine ⟨d, ?_, ?_, ⟨p, ?_⟩, ⟨q, ?_⟩⟩
  · intro t
    obtain ⟨hpu, hlq, hpl, huq, hnextP, hnextL⟩ := hc t
    have hpq := hpu.trans huq
    rw [du, dl, dl]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · split
      · exact le_rfl
      · exact hpu
    · split
      · exact le_rfl
      · exact hlq
    · split
      · exact hpq
      · exact hpl
    · split
      · exact hpq
      · exact huq
    · split
      next h =>
        subst t
        exact hp (PWNext p) (Finset.mem_univ _)
      next => exact hnextP
    · split
      next h =>
        rw [h]
        exact hq t (Finset.mem_univ _)
      next => exact hnextL
  · have mem (t : Fin r) (i : Fin 4) :
        PWSlot k a t.val (c (t, i)).val (i.val % 2) ∈ PWSelected k c :=
      Finset.mem_image.mpr ⟨(t, i), Finset.mem_univ _, rfl⟩
    intro x hx
    obtain ⟨⟨t, i⟩, _, rfl⟩ := Finset.mem_image.mp hx
    change PWSlot k a t.val (d (t, i)).val (i.val % 2) ∈ PWSelected k c
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · exact mem t 0
    · rw [dl]
      split
      · exact mem t 3
      · exact mem t 1
    · rw [du]
      split
      · exact mem t 0
      · exact mem t 2
    · exact mem t 3
  · exact ((du p).trans (ite_eq_left rfl)).symm
  · exact (dl q).trans (ite_eq_left rfl)

-- Minimality forces equality with the reduced selection. The two nonempty
-- sets of repeated coordinates enter the counting identity separately.
theorem S_width_v1 (coherence : T_coherence) (count : T_plan_count) : T_width := by
  intro k a r hk ha hr hodd hn A hA
  have test := coherence k a r hk ha hr hodd hn
  obtain ⟨c, hc, hsub⟩ := (test A).mp hA.1
  obtain ⟨d, hd, hdc, ⟨p, hp⟩, ⟨q, hq⟩⟩ := repeatExtremes k hr c hc
  have hdA := Finset.Subset.trans hdc hsub
  have heq : PWSelected k d = A := by
    refine Finset.Subset.antisymm hdA ?_
    intro x hx
    by_contra h
    exact hA.2 x hx ((test _).mpr ⟨d, hd, Finset.subset_erase.mpr ⟨hdA, h⟩⟩)
  refine ⟨?_, d, hd, heq⟩
  have hcount := (count k a r hk ha hr hodd hn).2.2.2 d
  rw [heq] at hcount
  have heven : 0 < (Finset.univ.filter fun t : Fin r => d (t, 0) = d (t, 2)).card :=
    Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  have hodd' : 0 < (Finset.univ.filter fun t : Fin r => d (t, 1) = d (t, 3)).card :=
    Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  unfold PWWidth
  omega

end ProtectiveWithdrawal.Cards
