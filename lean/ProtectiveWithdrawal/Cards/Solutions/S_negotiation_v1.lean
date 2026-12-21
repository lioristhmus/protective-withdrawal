module

public import ProtectiveWithdrawal.Cards.Theorems.T_negotiation
public import ProtectiveWithdrawal.Cards.Theorems.T_reg_cost
public import ProtectiveWithdrawal.Cards.Theorems.T_fifteen
public import ProtectiveWithdrawal.Cards.Theorems.T_lottery
public import ProtectiveWithdrawal.Cards.Theorems.T_mixed_zero
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma sumTwo {M : Type} [AddCommMonoid M] (f : Fin 2 → M) :
    (∑ i, f i) = f 0 + f 1 := by
  rw [Finset.univ_fin2, Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma minSplit (reg : T_reg_cost) (S : PWRegistration 7 2)
    (legal : PWRegLegal S) (success : PWRegSuccess S) :
    6 ≤ (S 0).card + (S 1).card ∧
    ((S 0).card + (S 1).card = 6 →
      ((S 0).card = 0 ∧ (S 1).card = 6) ∨
      ((S 0).card = 3 ∧ (S 1).card = 3) ∨
      ((S 0).card = 6 ∧ (S 1).card = 0)) := by
  have cost := (reg 7 2 3 (by decide) le_rfl le_rfl rfl rfl).1 S legal
  obtain ⟨lower, exactCost⟩ := cost.2.2 success
  rw [sumTwo] at lower exactCost
  refine ⟨lower, ?_⟩
  intro h
  obtain ⟨u, v, _, sizes⟩ := exactCost h
  have hu := sizes 0
  split_ifs at hu <;> omega

-- A successful unilateral change must still pay for six names in total.
private lemma equalValues (reg : T_reg_cost) (S : PWRegistration 7 2)
    (legal : PWRegLegal S) (n : ℕ) (size : ∀ j, (S j).card = n)
    (pay : ∀ j, 0 ≤ PWRegPayoff (fun _ => 7 / 2) S j ∧
      7 / 2 - (6 - (n : ℝ)) ≤ PWRegPayoff (fun _ => 7 / 2) S j) :
    PWRegPureNash (fun _ => 7 / 2) S := by
  refine ⟨legal, ?_⟩
  intro j A ha
  have hl : PWRegLegal (Function.update S j A) := by
    intro l
    by_cases e : l = j
    · subst l
      rw [Function.update_self]
      exact ha
    · rw [Function.update_of_ne e]
      exact legal l
  by_cases hs : PWRegSuccess (Function.update S j A)
  · apply le_trans _ (pay j).2
    have h := (minSplit reg _ hl hs).1
    have enough : 6 ≤ A.card + n := by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          size] at h
        exact h
      · rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self,
          size, add_comm] at h
        exact h
    have hcast : (6 : ℝ) ≤ (A.card : ℝ) + n := by exact_mod_cast enough
    rw [PWRegPayoff, ite_eq_left hs, mul_one, Function.update_self]
    linarith only [hcast]
  · apply le_trans _ (pay j).1
    rw [PWRegPayoff, ite_eq_right hs, mul_zero, Function.update_self]
    exact sub_nonpos.mpr (Nat.cast_nonneg _)

-- A player can always get at least zero by dropping its list. Any
-- successful list with nonnegative payoff must be within budget.
private lemma withdraw (v : Fin 2 → ℝ) (pos : ∀ j, 0 < v j)
    (fail : ∀ S : PWRegistration 7 2, PWRegLegal S →
      (∀ j, ((S j).card : ℝ) ≤ v j) → ¬ PWRegSuccess S)
    (S : PWRegistration 7 2) (legal : PWRegLegal S) (j : Fin 2) (hne : S j ≠ ∅)
    (h : v j < ((S j).card : ℝ) ∨ (∀ l, l ≠ j → ((S l).card : ℝ) ≤ v l)) :
    PWRegPayoff v S j < PWRegPayoff v (Function.update S j ∅) j := by
  apply lt_of_lt_of_le _ (show 0 ≤ PWRegPayoff v (Function.update S j ∅) j by
    rw [PWRegPayoff, Function.update_self, Finset.card_empty, Nat.cast_zero, sub_zero]
    split
    · rw [mul_one]
      exact (pos j).le
    · rw [mul_zero])
  rw [PWRegPayoff]
  by_cases hs : PWRegSuccess S
  · rw [ite_eq_left hs, mul_one, sub_neg]
    by_contra! hb
    apply fail S legal _ hs
    intro l
    by_cases e : l = j
    · exact e.symm ▸ hb
    · exact (h.resolve_left (not_lt.mpr hb)) l e
  · rw [ite_eq_right hs, mul_zero, sub_neg]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))

/-- Apply the minimum splits to both games. The 4-2 budget cannot realize
any minimum split. For the agreement, specialize the single-department
lottery and apply the same strict withdrawal comparison on each draw. -/
theorem S_negotiation_v1 (reg : T_reg_cost) (fifteen : T_fifteen)
    (lottery : T_lottery) (mixed : T_mixed_zero) : T_negotiation := by
  unfold T_negotiation
  intro H Z u v p L
  have hH : PWRegSuccess H := by
    have pool : PWRegPool H = PWOutside 7 2 ∪ {0, 5, 10} ∪ {3, 8, 13} := by
      unfold H PWRegPool
      decide +kernel
    rw [PWRegSuccess, pool, show ((4 * 7 + 1 : ℕ) : ℝ) = 29 by norm_num]
    exact fifteen.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have pos (j) : 0 < v j := by unfold v; split <;> norm_num
  have fail (S : PWRegistration 7 2) (legal : PWRegLegal S)
      (budget : ∀ j, ((S j).card : ℝ) ≤ v j) : ¬ PWRegSuccess S := by
    intro hs
    have h0 : (S 0).card < 5 := by
      have ht : ((S 0).card : ℝ) < (5 : ℕ) := lt_of_le_of_lt (budget 0) (by norm_num [v])
      exact Nat.cast_lt.mp ht
    have h1 : (S 1).card < 3 := by
      have ht : ((S 1).card : ℝ) < (3 : ℕ) := lt_of_le_of_lt (budget 1) (by norm_num [v])
      exact Nat.cast_lt.mp ht
    obtain ⟨lower, cases⟩ := minSplit reg S legal hs
    have bad := cases (by omega)
    omega
  have hp (j) : 0 < p j := by unfold p; split <;> norm_num
  have total : (∑ i, p i) = 1 := by rw [sumTwo]; norm_num [p]
  have hc (j) : 2 * ((3 : ℕ) : ℝ) * p j ≤ v j := by
    by_cases hj : j = 0 <;> norm_num [p, v, hj]
  obtain ⟨agreement, gains⟩ :=
    (lottery 7 2 3 (by decide) le_rfl le_rfl rfl rfl).2 v p hp total hc
  have size (i j : Fin 2) : (L i j).card = if j = i then 6 else 0 :=
    ((reg 7 2 3 (by decide) le_rfl le_rfl rfl rfl).2 i).2.2 j
  refine ⟨minSplit reg, ⟨hH, ?_, ?_⟩, fail, withdraw v pos fail, mixed 7 2 v pos fail,
    ?_, agreement, ?_, ?_⟩
  · have legal : PWRegLegal H := by unfold PWRegLegal H; decide +kernel
    have three : ∀ j, (H j).card = 3 := by unfold H; decide +kernel
    apply equalValues reg H legal 3 three
    intro j
    norm_num [PWRegPayoff, hH, three]
  · have legal : PWRegLegal Z := fun _ => Finset.empty_subset _
    have hz := fail Z legal (fun j => by simpa [Z] using (pos j).le)
    apply equalValues reg Z legal 0 (fun _ => rfl)
    intro j
    norm_num [PWRegPayoff, hz, Z]
  · unfold Z PWRegPool
    decide +kernel
  · intro j
    constructor
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · rw [size, ite_eq_left rfl]
        unfold p
        split <;> norm_num
      · intro i _ hne
        rw [size, ite_eq_right hne.symm, Nat.cast_zero, mul_zero]
    · rw [gains]
      by_cases hj : j = 0 <;> norm_num [v, p, hj]
  · intro i
    have cost : (L i i).card = 6 := by rw [size, ite_eq_left rfl]
    apply withdraw v pos fail (L i) (agreement.2.2.1 i).1 i
    · exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by rw [cost]; decide))
    · left
      rw [cost]
      unfold v
      split <;> norm_num

end ProtectiveWithdrawal.Cards
