module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_quiet_v1
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- The fifth and sixth quiet iterates in Appendix A.3 consist exactly
of the states lying below some listed corner. -/
def T_quiet_boxes : Prop :=
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) =>
    X x ∧ ∃ e, S (PWRecStep x e)
  let B := fun x : PWRecState =>
    ∃ b ∈ PWQuietBoxes, ∀ i, x i ≤ ((b >>> (5*i.val)) &&& 31)
  ∀ x, ((Q^[5] X) x ↔ B x) ∧ ((Q^[6] X) x ↔ B x)

end ProtectiveWithdrawal.Cards
