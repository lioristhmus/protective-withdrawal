module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix B.4 and the five-reader bounds in §6.2. With unrestricted
eligibility the calendar repeats two claims followed by nine days of
three. One causal schedule achieves deadline 24 and finishes returned
checks within 19 rounds. Deadline one fails and the least attainable
positive deadline lies between two and 24 inclusive. -/
def T_five : Prop :=
  let A := PWAuth (Finset.univ : Finset (PWReader 2))
  let feasible := fun D : ℕ => ∃ p : PWTaskPolicy 2,
    PWSchedule 2 3 (some 5) A 9 (29 / 10) (PWExact D) p
  (∀ t : ℕ, PWDemand (29 / 10) t = (if t % 10 = 0 then 2 else 3)) ∧
  (∃ p : PWTaskPolicy 2, PWSchedule 2 3 (some 5) A 9 (29 / 10) (PWExact 24) p ∧
    ∀ a r, PWLegal 3 Finset.univ a → PWLegal 5 Finset.univ r → PWOffered r (p a r) →
      ∀ i, PWExact 19 (PWReturned r i) (fun t => (p a r t).back i)) ∧
  ¬ feasible 1 ∧
  ∃ D : ℕ, 2 ≤ D ∧ D ≤ 24 ∧ feasible D ∧ ∀ d : ℕ, 1 ≤ d → feasible d → D ≤ d

end ProtectiveWithdrawal.Cards
