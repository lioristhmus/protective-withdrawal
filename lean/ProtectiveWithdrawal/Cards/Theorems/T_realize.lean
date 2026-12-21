module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- A causal reservation policy covering every interval for both queues
of each reader admits a causal schedule completing checks by the same
positive deadline. On every input, even outside the legal plays, it
keeps the holder and first readings and only reduces check counts. -/
def T_realize : Prop :=
  ∀ (k c g : ℕ) (mode : Option ℕ) (A : PWReader k → Finset (PWReader k))
    (B rate : ℝ) (D : ℕ), 1 ≤ D → ∀ p : PWTaskPolicy k,
    PWSchedule c g mode A B rate (PWCover D) p →
    ∃ q : PWTaskPolicy k, PWSchedule c g mode A B rate (PWExact D) q ∧
      ∀ a r t, (q a r t).holder = (p a r t).holder ∧
        (q a r t).first = (p a r t).first ∧
        ∀ i, (q a r t).own i ≤ (p a r t).own i ∧
          (q a r t).give i ≤ (p a r t).give i ∧
          (q a r t).back i ≤ (p a r t).back i

end ProtectiveWithdrawal.Cards
