module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendices B.2 and B.4. Suppose an interval-cover plan reserves no
ordinary handovers and matches each reader's returns from each length-T
block with reservations in the next block. A single causal schedule then
achieves the common deadline D and the shorter bound 2T − 1 for returns. -/
def T_exact_blocks : Prop :=
  ∀ (k g L : ℕ) (A : PWReader k → Finset (PWReader k)) (B rate : ℝ) (D T : ℕ),
    1 ≤ T → 2 * T - 1 ≤ D → ∀ p : PWTaskPolicy k,
    PWSchedule 2 g (some L) A B rate (PWCover D) p →
    (∀ a r, PWLegal g Finset.univ a → PWLegal L Finset.univ r → PWOffered r (p a r) →
      (∀ t i, (p a r t).give i = 0) ∧
      (∀ j i, (∑ u ∈ Finset.range T, (p a r ((j + 1) * T + u)).back i) =
        ∑ u ∈ Finset.range T, PWReturned r i (j * T + u))) →
    ∃ q : PWTaskPolicy k, PWSchedule 2 g (some L) A B rate (PWExact D) q ∧
      ∀ a r, PWLegal g Finset.univ a → PWLegal L Finset.univ r → PWOffered r (q a r) →
        ∀ i, PWExact (2 * T - 1) (PWReturned r i) (fun t => (q a r t).back i)

end ProtectiveWithdrawal.Cards
