module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- In Appendix A.3, start with all fifteen loads in [0,4]. A quiet
step is automatically safe at six. The quiet and full predecessor
operators are monotone and preserve game families. Their successive
iterates (five quiet rounds before iterating the full operator) decrease
and are downward closed. The twelfth full iterate is empty. -/
def T_terminal : Prop :=
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) =>
    X x ∧ ∃ e, S (PWRecStep x e)
  let Φ := fun (S : PWRecState → Prop) (x : PWRecState) =>
    Q S x ∧ ∀ f ∈ PWOutside 7 2, ∃ u : List (PWReader 7),
      u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧ S ((f :: u).foldl PWRecStep x)
  let inc := fun (S T : PWRecState → Prop) => ∀ x, S x → T x
  let down := fun (S : PWRecState → Prop) =>
    ∀ x y : PWRecState, S x → (∀ i, y i ≤ x i) → S y
  let A := fun n : ℕ => Q^[n] X
  let B := fun j : ℕ => Φ^[j] (A 5)
  (∀ x, X x → ∀ e, PWRecSafe x [e] 6) ∧
  (∀ S T, inc S T → inc (Q S) (Q T) ∧ inc (Φ S) (Φ T)) ∧
  (∀ S, inc (Φ S) (Q S)) ∧
  (∀ W, PWRecGame W → inc W X ∧
    (∀ S, inc W S → inc W (Φ S)) ∧ (∀ n, inc W (A n)) ∧ ∀ j, inc W (B j)) ∧
  (∀ n, inc (A (n+1)) (A n) ∧ down (A n)) ∧
  (∀ j, inc (B (j+1)) (B j) ∧ down (B j)) ∧
  ∀ x, ¬ B 12 x

end ProtectiveWithdrawal.Cards
