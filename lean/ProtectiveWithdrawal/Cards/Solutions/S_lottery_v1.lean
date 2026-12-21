module

public import ProtectiveWithdrawal.Cards.Theorems.T_lottery
public import ProtectiveWithdrawal.Cards.Theorems.T_reg_cost
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- Sum participation constraints over all departments and then exchange
-- the two finite sums to apply the cost bound separately on each draw.
private lemma coversCost {k a r m : ℕ} {v : Fin a → ℝ} {p : Fin m → ℝ}
    {S : Fin m → PWRegistration k a} (h : PWAgreement v Finset.univ p S)
    (cost : ∀ i, 2 * r ≤ ∑ j, (S i j).card) :
    2 * (r : ℝ) ≤ ∑ j, v j := by
  obtain ⟨hp, hsum, hreg, hpart, _⟩ := h
  have bound (i : Fin m) : (∑ j, PWRegPayoff v (S i) j) ≤
      (∑ j, v j) - 2 * (r : ℝ) := by
    simp only [PWRegPayoff, (hreg i).2, ite_true, mul_one, Finset.sum_sub_distrib]
    apply sub_le_sub_left
    rw [← Nat.cast_sum]
    exact_mod_cast cost i
  apply sub_nonneg.mp
  calc
    0 ≤ ∑ j, PWRegExpected v p S j :=
      Finset.sum_nonneg fun j hj => hpart j hj
    _ = ∑ i, p i * ∑ j, PWRegPayoff v (S i) j := by
      simp only [PWRegExpected, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ i, p i * ((∑ j, v j) - 2 * (r : ℝ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (hp i).le
    _ = (∑ j, v j) - 2 * (r : ℝ) := by rw [← Finset.sum_mul, hsum, one_mul]

-- In the single-department lottery the only cost term for j is on draw j.
private lemma drawPayoff {k a r : ℕ} (v p : Fin a → ℝ) (hsum : (∑ i, p i) = 1)
    (S : Fin a → PWRegistration k a) (success : ∀ i, PWRegSuccess (S i))
    (cost : ∀ i j, (S i j).card = if j = i then 2 * r else 0) (j : Fin a) :
    PWRegExpected v p S j = v j - 2 * (r : ℝ) * p j := by
  have hc : (∑ i, p i * ((S i j).card : ℝ)) = 2 * (r : ℝ) * p j := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [cost, ite_eq_left rfl, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    · intro i _ hne
      rw [cost, ite_eq_right (Ne.symm hne), Nat.cast_zero, mul_zero]
  simp only [PWRegExpected, PWRegPayoff, success, ite_true, mul_one, mul_sub,
    Finset.sum_sub_distrib]
  rw [hc, ← Finset.sum_mul, hsum, one_mul]

/-- Apply the minimum cost to arbitrary agreements. In the other direction
normalize the values to probabilities and use the single-department draws. -/
theorem S_lottery_v1 (reg : T_reg_cost) : T_lottery := by
  intro k a r hk ha hr hodd hn
  obtain ⟨lower, single⟩ := reg k a r hk ha hr hodd hn
  let S : Fin a → PWRegistration k a := fun i j => if j = i then PWDept k a j.val else ∅
  have lottery (v p : Fin a → ℝ) (hp : ∀ j, 0 < p j) (hsum : (∑ j, p j) = 1)
      (hcost : ∀ j, 2 * (r : ℝ) * p j ≤ v j) :
      PWAgreement v Finset.univ p S ∧
      ∀ j, PWRegExpected v p S j = v j - 2 * (r : ℝ) * p j := by
    have payoff := drawPayoff (r := r) v p hsum S (fun i => (single i).2.1)
      (fun i => (single i).2.2)
    refine ⟨⟨hp, hsum, fun i => ⟨(single i).1, (single i).2.1⟩, ?_, ?_⟩, payoff⟩
    · intro j _
      rw [payoff]
      exact sub_nonneg.mpr (hcost j)
    · exact fun _ j hj => (hj (Finset.mem_univ j)).elim
  refine ⟨?_, lottery⟩
  intro v hv
  constructor
  · rintro ⟨m, p, X, h⟩
    apply coversCost h
    intro i
    obtain ⟨legal, success⟩ := h.2.2.1 i
    exact ((lower (X i) legal).2.2 success).1
  · intro h
    let total := ∑ j, v j
    have ht : 0 < total :=
      Finset.sum_pos (fun j _ => hv j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let p : Fin a → ℝ := fun j => v j / total
    have hp (j) : 0 < p j := div_pos (hv j) ht
    have hsum : (∑ j, p j) = 1 := by
      simp only [p, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ ht.ne'
    have hcost (j) : 2 * (r : ℝ) * p j ≤ v j := by
      calc
        _ ≤ total * p j := mul_le_mul_of_nonneg_right h (hp j).le
        _ = v j := by rw [mul_comm]; exact div_mul_cancel₀ _ ht.ne'
    exact ⟨a, p, S, (lottery v p hp hsum hcost).1⟩

end ProtectiveWithdrawal.Cards
