module

public import ProtectiveWithdrawal.Cards.Definitions.D_stages_v1
public import Mathlib.Logic.Function.Iterate
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3. For any full iterate after five quiet rounds, take two
lists of packed points in the cube. The first points pass the level test
and the reflections of the second points fail it, using orbit representatives.
If the two lower box unions have sizes c and the remaining volume of the
cube, then the iterate has size c. -/
def T_count_from_corners : Prop :=
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) =>
    X x ∧ ∃ e, S (PWRecStep x e)
  let Φ := fun (S : PWRecState → Prop) (x : PWRecState) =>
    Q S x ∧ ∀ f ∈ PWOutside 7 2, ∃ u : List (PWReader 7),
      u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧ S ((f :: u).foldl PWRecStep x)
  let A := fun j : ℕ => Φ^[j] (Q^[5] X)
  ∀ (j : ℕ) (P N : List ℕ) (c : ℕ),
    (∀ b ∈ P, (∃ x : PWRecState, X x ∧ PWPack x = b) ∧ PWLevel j (PWOrbit b)) →
    (∀ b ∈ N, (∃ x : PWRecState, X x ∧ PWPack x = b) ∧
      ¬ PWLevel j (PWOrbit (4 * PWOnes - b))) →
    Nat.card {x : PWRecState // ∃ b ∈ P, ∀ i, x i ≤ ((b >>> (5*i.val)) &&& 31)} = c →
    Nat.card {x : PWRecState // ∃ b ∈ N, ∀ i, x i ≤ ((b >>> (5*i.val)) &&& 31)} + c = 5^15 →
    Nat.card {x : PWRecState // A j x} = c

end ProtectiveWithdrawal.Cards
