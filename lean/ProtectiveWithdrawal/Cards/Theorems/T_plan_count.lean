module

public import ProtectiveWithdrawal.Cards.Definitions.D_plan_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_offers_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendices C.3, C.4 and D. Each nonfixed slot identifies its block,
department and parity, and belongs to exactly the indicated department.
For any plan, counting distinct selected names and restoring the repeated
even and odd coordinates gives four entries per block. -/
def T_plan_count : Prop :=
  ∀ (k a r : ℕ), 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    (∀ (t u : Fin r) (j i : Fin a) (p q : ℕ), p < 2 → q < 2 →
      (PWSlot k a t.val j.val p = PWSlot k a u.val i.val q ↔ t = u ∧ j = i ∧ p = q)) ∧
    (∀ (t : Fin r) (j i : Fin a) (p : ℕ), p < 2 →
      (PWSlot k a t.val j.val p ∈ PWDept k a i.val ↔ j = i)) ∧
    (∀ (t : Fin r) (j : Fin a) (p : ℕ), p < 2 →
      PWSlot k a t.val j.val p ∈ PWNames k a) ∧
    (∀ c : PWPlan a r,
      (PWSelected k c).card +
        (Finset.univ.filter fun t : Fin r => c (t, 0) = c (t, 2)).card +
        (Finset.univ.filter fun t : Fin r => c (t, 1) = c (t, 3)).card = 4 * r)

end ProtectiveWithdrawal.Cards
