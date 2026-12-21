module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1
public import Mathlib.Logic.Function.Iterate
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3. For any initial holder, in particular each of the three
forced holders, exactly 252 four-day continuations from zero stay within
six throughout the five-day word and end in the fifth quiet iterate of X. -/
def T_all_replies : Prop :=
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) =>
    X x ∧ ∃ e, S (PWRecStep x e)
  ∀ f : PWReader 7, Nat.card {u : List (PWReader 7) //
    u.length = 4 ∧ PWRecSafe 0 (f :: u) 6 ∧
      (Q^[5] X) ((f :: u).foldl PWRecStep 0)} = 252

end ProtectiveWithdrawal.Cards
