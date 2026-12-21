module

public import ProtectiveWithdrawal.Cards.Theorems.T_day_sum
public import ProtectiveWithdrawal.Cards.Theorems.T_frequency
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Sum the slot bounds over workers. Exchange the order of summation
in the routing matrix to recover the two handover totals from its rows. -/
theorem S_day_sum_v1 (frequency : T_frequency) : T_day_sum := by
  unfold T_day_sum
  rintro k c q d hk ⟨_, h, _, rows, cols⟩
  have cap : (∑ j : PWReader k, if j ∈ PWActive d.holder then 2 else 0) =
      2 * (k + 1) := by
    rw [← (frequency k hk).1 d.holder, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : PWDist d.holder i % 2 = 1 <;> simp [PWActive, he]
  have matrix : (∑ j, ∑ i, h i j) = (∑ i, d.give i) + (∑ i, d.back i) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => rows i
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => cols j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, matrix, cap] at hs
  exact hs

end ProtectiveWithdrawal.Cards
