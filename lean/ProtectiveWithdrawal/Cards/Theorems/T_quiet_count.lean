module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1
public import Mathlib.Logic.Function.Iterate
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- The size of the fifth quiet iterate in Appendix A.3. -/
def T_quiet_count : Prop :=
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) =>
    X x ∧ ∃ e, S (PWRecStep x e)
  Nat.card {x : PWRecState // (Q^[5] X) x} = 1918868854

end ProtectiveWithdrawal.Cards
