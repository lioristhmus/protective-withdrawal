module

public import ProtectiveWithdrawal.Cards.Definitions.D_stages_v1
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3. At every depth after the five quiet rounds, membership
of a state in the full iterate agrees with the packed test both at that
state and at its orbit representative, for initial loads at most four. -/
def T_packed_stages : Prop :=
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) =>
    X x ∧ ∃ e, S (PWRecStep x e)
  let Φ := fun (S : PWRecState → Prop) (x : PWRecState) =>
    Q S x ∧ ∀ f ∈ PWOutside 7 2, ∃ u : List (PWReader 7),
      u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧ S ((f :: u).foldl PWRecStep x)
  let A := fun j : ℕ => Φ^[j] (Q^[5] X)
  ∀ j x, X x → (A j x ↔ PWLevel j (PWPack x)) ∧
    (A j x ↔ PWLevel j (PWOrbit (PWPack x)))

end ProtectiveWithdrawal.Cards
