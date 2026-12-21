module

public import ProtectiveWithdrawal.Cards.Theorems.T_unanimity
public import ProtectiveWithdrawal.Cards.Theorems.T_reg_cost
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- On a minimum list no nonsigner can contribute even one block.
-- Above the minimum it suffices to subtract the nonsigners' budgets.
private lemma signerCost {a : ℕ} (ha : 3 ≤ a) (J : Finset (Fin a)) (hj : J.card < a)
    (c : Fin a → ℕ) (bound : ∀ j ∉ J, c j ≤ 2)
    (lower : 2 * a ≤ ∑ j, c j)
    (minimum : (∑ j, c j) = 2 * a → ∃ u v : Fin a, u ≤ v ∧
      ∀ j, c j = (if j = u then a else 0) + (if j = v then a else 0)) :
    2 * J.card + 1 ≤ ∑ j ∈ J, c j := by
  have splitCost := Finset.sum_add_sum_compl J c
  by_cases heq : (∑ j, c j) = 2 * a
  · obtain ⟨u, v, _, hc⟩ := minimum heq
    have hz : ∑ j ∈ Jᶜ, c j = 0 := by
      apply Finset.sum_eq_zero
      intro j h
      have hsmall := bound j (Finset.mem_compl.mp h)
      have hx := hc j
      split at hx <;> split at hx <;> omega
    omega
  · have hle : (∑ j ∈ Jᶜ, c j) ≤ ∑ _j ∈ Jᶜ, 2 :=
      Finset.sum_le_sum fun j h => bound j (Finset.mem_compl.mp h)
    rw [Finset.sum_const, Nat.nsmul_eq_mul] at hle
    have hcard := J.card_add_card_compl
    rw [Fintype.card_fin] at hcard
    omega

-- On a successful draw the empty list guarantees at least zero.
private lemma costOfResponse {k a : ℕ} {v : Fin a → ℝ} {S : PWRegistration k a}
    (hs : PWRegSuccess S) (j : Fin a) (hv : 0 ≤ v j) (hb : PWRegBestResponse v S j) :
    ((S j).card : ℝ) ≤ v j := by
  have hempty : 0 ≤ PWRegPayoff v (Function.update S j ∅) j := by
    by_cases he : PWRegSuccess (Function.update S j ∅) <;>
      simp [PWRegPayoff, he, hv]
  have hcomp := hempty.trans (hb ∅ (Finset.empty_subset _))
  simpa only [PWRegPayoff, ite_eq_left hs, mul_one, sub_nonneg] using hcomp

/-- A proper set of signers would have negative total payoff on each
draw, contradicting participation after taking expectations. The same
cost bound for the empty set rules out all budget-feasible successes. -/
theorem S_unanimity_v1 (cost : T_reg_cost) : T_unanimity := by
  intro k a r hk ha hr hodd hn har ε hpos hε v
  subst r
  have hreal : (3 : ℝ) ≤ a := by exact_mod_cast hr
  have he := (lt_div_iff₀ (by linarith : 0 < (a : ℝ) - 1)).mp hε
  have heone : ε < 1 := by
    have hs := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ a - 1) hpos.le
    linarith
  have small (n : ℕ) (h : (n : ℝ) ≤ 2 + ε) : n ≤ 2 := by
    have hlt : (n : ℝ) < 3 := by linarith
    have : n < 3 := by exact_mod_cast hlt
    omega
  have pay (J : Finset (Fin a)) (hj : J.card < a) (S : PWRegistration k a)
      (hl : PWRegLegal S) (hs : PWRegSuccess S)
      (hb : ∀ j ∉ J, ((S j).card : ℝ) ≤ v j) :
      2 * J.card + 1 ≤ ∑ j ∈ J, (S j).card := by
    obtain ⟨lower, minimum⟩ := ((cost k a a hk ha hr hodd hn).1 S hl).2.2 hs
    exact signerCost hr J hj (fun j => (S j).card)
      (fun j h => small _ (hb j h)) lower minimum
  constructor
  · rintro J ⟨m, p, S, hp, hnorm, hgood, hpart, hbest⟩
    by_contra hne
    have hj : J.card < a := by
      simpa only [Fintype.card_fin] using J.card_lt_iff_ne_univ.mpr hne
    have hcard : (J.card : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt hj
    have hextra : ε * J.card < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) hpos.le) he
    have loss (i : Fin m) : (∑ j ∈ J, PWRegPayoff v (S i) j) < 0 := by
      obtain ⟨hl, hs⟩ := hgood i
      have hcost := pay J hj (S i) hl hs fun j h => costOfResponse hs j (by unfold v; linarith) (hbest i j h)
      have hrealcost : 2 * (J.card : ℝ) + 1 ≤ ↑(∑ j ∈ J, (S i j).card) := by
        exact_mod_cast hcost
      simp only [PWRegPayoff, ite_eq_left hs, mul_one, v, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum]
      linarith only [hrealcost, hextra]
    have outcomes : (Finset.univ : Finset (Fin m)).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hempty
      rw [hempty, Finset.sum_empty] at hnorm
      exact zero_ne_one hnorm
    have htotal : 0 ≤ ∑ j ∈ J, PWRegExpected v p S j := Finset.sum_nonneg hpart
    unfold PWRegExpected at htotal
    rw [Finset.sum_comm] at htotal
    apply (not_lt_of_ge htotal)
    refine lt_of_lt_of_eq (Finset.sum_lt_sum_of_nonempty outcomes
      (g := fun _ => (0 : ℝ)) ?_) (Finset.sum_const_zero)
    intro i _
    rw [← Finset.mul_sum]
    exact mul_neg_of_pos_of_neg (hp i) (loss i)
  · intro S hl hb hs
    have h := pay ∅ (by rw [Finset.card_empty]; omega) S hl hs fun j _ => hb j
    simp at h

end ProtectiveWithdrawal.Cards
