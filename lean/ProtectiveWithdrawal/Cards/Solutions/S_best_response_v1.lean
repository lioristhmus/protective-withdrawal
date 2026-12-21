module

public import ProtectiveWithdrawal.Cards.Theorems.T_best_response
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- A unilateral update leaves the predecessor's action fixed. Compare the two
possible actions for each predecessor action and offer status. -/
theorem S_best_response_v1 : T_best_response := by
  unfold T_best_response
  intro I _ pred hp holder allowance ha s cost
  refine forall_congr' fun i => ?_
  simp only [Bool.forall_bool, cost, Function.update_self, Function.update_of_ne (hp i)]
  cases s i <;> cases s (pred i) <;> by_cases h : holder = some i <;>
    simp [h] <;> linarith only [ha]

end ProtectiveWithdrawal.Cards
