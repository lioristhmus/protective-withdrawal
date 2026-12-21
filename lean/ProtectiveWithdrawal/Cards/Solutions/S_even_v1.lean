module

public import ProtectiveWithdrawal.Cards.Theorems.T_even
public import ProtectiveWithdrawal.Cards.Theorems.T_best_response
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Assign work to even labels. The predecessor of zero is odd, so the
same local response holds across the wrap as on the rest of the cycle. -/
theorem S_even_v1 (best : T_best_response) : T_even := by
  unfold T_even
  intro k hk Reader pred cost
  let s (i : Reader) := decide (i.val % 2 = 0)
  have alt (i : Reader) : s i = true ↔ s (pred i) = false := by
    simp only [s, decide_eq_true_eq, decide_eq_false_iff_not, pred]
    split <;> omega
  have distinct (i : Reader) : pred i ≠ i := by
    have h : (pred i).val ≠ i.val := by
      dsimp only [pred]
      split <;> omega
    exact fun he => h (congrArg Fin.val he)
  refine ⟨s, alt, ?_⟩
  unfold T_best_response at best
  have rule := best Reader pred distinct none 1 one_half_lt_one s
  simp only [reduceCtorEq, ite_false, or_false] at rule
  exact rule.mpr alt

end ProtectiveWithdrawal.Cards
