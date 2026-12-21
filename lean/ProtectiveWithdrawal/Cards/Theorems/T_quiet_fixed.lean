module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Five quiet iterations suffice for stabilization in Appendix A.3. -/
def T_quiet_fixed : Prop :=
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) =>
    X x ∧ ∃ e, S (PWRecStep x e)
  ∀ x, (Q^[5] X) x ↔ (Q^[6] X) x

end ProtectiveWithdrawal.Cards
