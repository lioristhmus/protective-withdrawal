module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- At scaled capacity seven there is a set of states containing zero and
bounded by five at each possible request date. An ordinary round can keep
the state in the set. Every initial holder admits a four-round continuation
which keeps all prefixes safe and returns to the set. -/
def T_upper_invariant : Prop :=
  ∃ W : PWRecState → Prop, W 0 ∧ ∀ x, W x →
    (∀ i, x i ≤ 5) ∧
    (∃ e, W (PWRecStep x e)) ∧
    (∀ f : PWReader 7, ∃ u : List (PWReader 7),
      u.length = 4 ∧ PWRecSafe x (f :: u) 7 ∧ W ((f :: u).foldl PWRecStep x))

end ProtectiveWithdrawal.Cards
