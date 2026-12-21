module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- At a date when a request is possible, a state is winning if one causal
policy honors every legal stream and keeps the scaled loads at most six.
Every winning state lies in the four-unit cube, is preserved by both
predecessor tests on supersets, and survives every quiet iterate and
every full iterate after the first five quiet tests. -/
def T_winning_states : Prop :=
  let W := fun x : PWRecState =>
    ∃ p : PWPolicy 7, PWCausal p ∧ ∀ a, PWLegal 5 Finset.univ a →
      (∀ t i, a t = some i → p a t ∈ PWAuth (PWOutside 7 2) i) ∧
      ∃ L : ℕ → PWRecState, L 0 = x ∧
        (∀ t, L (t + 1) = PWRecStep (L t) (p a t)) ∧ ∀ t i, L t i ≤ 6
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) =>
    X x ∧ ∃ e, S (PWRecStep x e)
  let Φ := fun (S : PWRecState → Prop) (x : PWRecState) =>
    Q S x ∧ ∀ f ∈ PWOutside 7 2, ∃ u : List (PWReader 7),
      u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧ S ((f :: u).foldl PWRecStep x)
  let inc := fun (S T : PWRecState → Prop) => ∀ x, S x → T x
  let A := fun n : ℕ => Q^[n] X
  let B := fun j : ℕ => Φ^[j] (A 5)
  inc W X ∧ (∀ S, inc W S → inc W (Φ S) ∧ inc (Φ S) (Q S)) ∧
    (∀ n, inc W (A n)) ∧ ∀ j, inc W (B j)

end ProtectiveWithdrawal.Cards
