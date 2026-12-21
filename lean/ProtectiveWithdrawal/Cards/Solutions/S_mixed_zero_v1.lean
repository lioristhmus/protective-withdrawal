module

public import ProtectiveWithdrawal.Cards.Theorems.T_mixed_zero
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k a : ℕ} {v : Fin a → ℝ} {S : PWRegistration k a} {j : Fin a}

private lemma emptyListNonneg (hv : 0 < v j) (he : S j = ∅) :
    0 ≤ PWRegPayoff v S j := by
  unfold PWRegPayoff
  rw [he, Finset.card_empty, Nat.cast_zero, sub_zero]
  split
  · rw [mul_one]
    exact hv.le
  · exact (mul_zero _).symm.le

private lemma withinValue (hv : 0 < v j) (hp : 0 ≤ PWRegPayoff v S j) :
    ((S j).card : ℝ) ≤ v j := by
  unfold PWRegPayoff at hp
  apply (sub_nonneg.mp hp).trans
  split
  · exact (mul_one _).le
  · rw [mul_zero]
    exact hv.le

private lemma failureEmpty (hf : ¬ PWRegSuccess S) (hp : 0 ≤ PWRegPayoff v S j) :
    S j = ∅ := by
  unfold PWRegPayoff at hp
  rw [ite_eq_right hf, mul_zero] at hp
  exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp
    (le_antisymm (sub_nonneg.mp hp) (Nat.cast_nonneg _)))

/-- A supported response must give at least zero in some realization of
the other departments' choices. Otherwise the empty list beats it strictly. -/
private lemma supportWitness {m : Fin a → ℕ} {w : ∀ l, Fin (m l) → ℝ}
    {x : ∀ l, Fin (m l) → Finset (PWReader k)} (hv : ∀ l, 0 < v l)
    (hn : PWRegMixedNash v w x) (j : Fin a) (i : Fin (m j)) :
    ∃ R : PWRegistration k a, (∀ l, ∃ t, R l = x l t) ∧ R j = x j i ∧
      0 ≤ PWRegPayoff v R j := by
  classical
  have hne (l : Fin a) : Nonempty (Fin (m l)) := by
    by_contra h
    let _ : IsEmpty (Fin (m l)) := not_nonempty_iff.mp h
    have hsum := hn.2.1 l
    simp at hsum
  let draw : ∀ l, Fin (m l) := fun l => Classical.choice (hne l)
  by_contra hnone
  apply (not_lt_of_ge (hn.2.2.2 j i ∅ (Finset.empty_subset _)))
  unfold PWRegFixedPayoff
  refine Finset.sum_lt_sum_of_nonempty ⟨draw, Finset.mem_univ _⟩ ?_
  intro ω _
  apply mul_lt_mul_of_pos_left _ (Finset.prod_pos fun l _ => hn.1 l (ω l))
  refine lt_of_lt_of_le ?_ (emptyListNonneg (hv j) (Function.update_self _ _ _))
  apply lt_of_not_ge
  intro hp
  apply hnone
  refine ⟨_, ?_, Function.update_self _ _ _, hp⟩
  intro l
  by_cases hl : l = j
  · subst l
    exact ⟨i, Function.update_self _ _ _⟩
  · exact ⟨ω l, Function.update_of_ne hl _ _⟩

/-- Nonnegative realized payoffs force every supported action within budget.
Failure then forces each such action to be empty. For the converse, lift
the pure best response inequality to every term of the finite sum. -/
theorem S_mixed_zero_v1 : T_mixed_zero := by
  unfold T_mixed_zero
  intro k a v hv hfail
  let Z : PWRegistration k a := fun _ => ∅
  have hz : PWRegPureNash v Z := by
    refine ⟨fun _ => Finset.empty_subset _, ?_⟩
    intro j A hA
    apply le_trans _ (emptyListNonneg (hv j) (show Z j = ∅ from rfl))
    by_contra! hp
    have hf : ¬ PWRegSuccess (Function.update Z j A) := by
      apply hfail
      · intro l
        by_cases hl : l = j
        · subst l
          rw [Function.update_self]
          exact hA
        · rw [Function.update_of_ne hl]
          exact Finset.empty_subset _
      · intro l
        by_cases hl : l = j
        · subst l
          exact withinValue (hv j) hp.le
        · rw [Function.update_of_ne hl]
          simpa [Z] using (hv l).le
    unfold PWRegPayoff at hp
    rw [ite_eq_right hf, mul_zero] at hp
    exact (not_lt_of_ge (Nat.cast_nonneg _)) (sub_pos.mp hp)
  refine ⟨hz, ?_, ?_⟩
  · intro S hn
    have hp (j : Fin a) : 0 ≤ PWRegPayoff v S j :=
      (emptyListNonneg (hv j) (Function.update_self _ _ _)).trans
        (hn.2 j ∅ (Finset.empty_subset _))
    have hf := hfail S hn.1 (fun j => withinValue (hv j) (hp j))
    exact fun j => failureEmpty hf (hp j)
  · intro m w x hw hsum
    constructor
    · intro hn
      have hb (j : Fin a) (i : Fin (m j)) : ((x j i).card : ℝ) ≤ v j := by
        obtain ⟨R, _, hj, hp⟩ := supportWitness hv hn j i
        rw [← hj]
        exact withinValue (hv j) hp
      intro j i
      obtain ⟨R, hR, hj, hp⟩ := supportWitness hv hn j i
      have hf : ¬ PWRegSuccess R := by
        apply hfail
        · intro l
          obtain ⟨t, ht⟩ := hR l
          rw [ht]
          exact hn.2.2.1 l t
        · intro l
          obtain ⟨t, ht⟩ := hR l
          rw [ht]
          exact hb l t
      exact hj.symm.trans (failureEmpty hf hp)
    · intro he
      refine ⟨hw, hsum, ?_, ?_⟩
      · intro j i
        rw [he j i]
        exact Finset.empty_subset _
      · intro j i A hA
        unfold PWRegFixedPayoff
        apply Finset.sum_le_sum
        intro ω _
        apply mul_le_mul_of_nonneg_left _ (Finset.prod_pos fun l _ => hw l (ω l)).le
        have hZ : (fun l => x l (ω l)) = Z := funext fun l => he l (ω l)
        rw [hZ, show x j i = Z j from he j i, Function.update_eq_self]
        exact hz.2 j A hA

end ProtectiveWithdrawal.Cards
