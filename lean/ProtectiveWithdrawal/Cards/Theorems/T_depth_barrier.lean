module

public import ProtectiveWithdrawal.Cards.Definitions.D_arena_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- At every stage the packed states are closed under rotation and
reflection and allow five quiet rounds. If each positive stage also
admits both replies into the preceding stage, stage twelve omits zero. -/
def T_depth_barrier : Prop :=
  ∀ V : ℕ → ℕ → Prop,
    (∀ j x, V j x → V j (PWSpin x) ∧ V j (PWFlip x) ∧ PWLive 5 x = true) →
    (∀ j x, V (j+1) x →
      (∃ b ∈ PWBumps, PWPackedWithin (PWPackedStep x b) 4 = true ∧
        V j (PWPackedStep x b)) ∧
      ∃ w ∈ PWTails, ∃ y, PWPlay x (PWBump 4 :: w) = some y ∧ V j y) →
    ¬ V 12 0

end ProtectiveWithdrawal.Cards
