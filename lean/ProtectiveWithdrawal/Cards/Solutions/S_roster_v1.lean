module

public import ProtectiveWithdrawal.Cards.Theorems.T_roster
public import ProtectiveWithdrawal.Cards.Theorems.T_best_response
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Cut the cycle at the only possible recipient, choosing any cut when
there is no offer. All other edges alternate, so the two ends of the path
agree. The local rule then forces both to work and forces a payment at the cut.
Conversely the prescribed parity pattern satisfies every local rule. -/
theorem S_roster_v1 (best : T_best_response) : T_roster := by
  unfold T_roster
  intro k hk holder allowance ha s pred dist cost optimal
  have fixedFree (i) : pred i ≠ i := by
    have h : (pred i).val ≠ i.val := by
      dsimp only [pred]
      split <;> omega
    exact fun he => h (congrArg Fin.val he)
  unfold T_best_response at best
  have rule : optimal ↔ ∀ i, s i = true ↔ s (pred i) = false ∨ holder = some i :=
    best _ pred fixedFree holder allowance ha s
  have selfDist (e) : dist e e = 0 := by simp [dist]
  have lastDist (e) : dist e (pred e) = 2 * k := by
    dsimp only [dist, pred]
    split_ifs <;> omega
  have step (e i) (hne : i ≠ e) : dist e i = dist e (pred i) + 1 := by
    dsimp only [dist, pred]
    split_ifs <;> omega
  have rest (a : Bool) : a = false ↔ ¬ a = true := by cases a <;> simp
  have work (a : Bool) : a = true ↔ ¬ a = false := by cases a <;> simp
  have classify : optimal ↔ ∃ e, holder = some e ∧ ∀ i, s i = false ↔ dist e i % 2 = 1 := by
    constructor
    · intro ho
      have localRule := rule.mp ho
      have cut : ∃ e, ∀ i, holder = some i → i = e := by
        cases holder with
        | none => exact ⟨0, by simp⟩
        | some e =>
          refine ⟨e, ?_⟩
          intro i hi
          injection hi with hei
          exact hei.symm
      obtain ⟨e, onlyCut⟩ := cut
      have alt (i) (hne : i ≠ e) : s i = true ↔ s (pred i) = false := by
        have hn : holder ≠ some i := fun h => hne (onlyCut i h)
        simpa [hn] using localRule i
      have pattern (d : ℕ) : ∀ i, dist e i = d →
          (s i = false ↔ d % 2 = if s e = true then 1 else 0) := by
        induction d with
        | zero =>
          intro i hi
          have eq : i = e := by
            by_contra hne
            have hs := step e i hne
            omega
          subst i
          cases s e <;> simp
        | succ d ih =>
          intro i hi
          have hne : i ≠ e := by
            intro eq
            rw [eq, selfDist] at hi
            omega
          have hs := step e i hne
          rw [rest, alt i hne, ih (pred i) (by omega)]
          split <;> omega
      have hp := pattern (2 * k) (pred e) (lastDist e)
      have even : (2 * k) % 2 = 0 := by omega
      rw [even] at hp
      have he : s e = true := by
        by_contra hn
        have hr : s (pred e) = false := hp.mpr (by simp [hn])
        exact hn ((localRule e).mpr (Or.inl hr))
      have paid : holder = some e := by
        apply ((localRule e).mp he).resolve_left
        intro hr
        have bad := hp.mp hr
        simp [he] at bad
      refine ⟨e, paid, ?_⟩
      intro i
      simpa [he] using pattern (dist e i) i rfl
    · rintro ⟨e, paid, breaks⟩
      apply rule.mpr
      intro i
      rw [work, breaks i, breaks (pred i)]
      by_cases hi : i = e
      · subst i
        simp [selfDist, paid]
      · have hn : holder ≠ some i := by
          intro hi'
          rw [paid] at hi'
          injection hi' with hei
          exact hi hei.symm
        rw [or_iff_left hn]
        have hs := step e i hi
        omega
  refine ⟨classify, ?_⟩
  intro ho i
  have r := rule.mp ho i
  constructor
  · exact or_iff_not_imp_right.mpr fun h => r.mpr (Or.inl ((rest _).mpr h))
  · constructor
    · rintro ⟨hi, hp⟩
      exact (r.mp hi).resolve_left ((work _).mp hp)
    · intro paid
      obtain ⟨e, he, breaks⟩ := classify.mp ho
      rw [paid] at he
      injection he with hie
      subst e
      refine ⟨r.mpr (Or.inr paid), (work _).mpr ?_⟩
      rw [breaks, lastDist]
      omega

end ProtectiveWithdrawal.Cards
