module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1
public import Mathlib.Algebra.Notation.Pi.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Feasibility with both departmental rules, five-round spacing and real
recovery R. The restriction R ≥ 8 is imposed by the theorem. -/
def PWRecFeasible (R B : ℝ) : Prop :=
  ∃ policy : PWPolicy 7, PWCausal policy ∧
    ∀ a, PWLegal 5 Finset.univ a →
      (∀ t i, a t = some i → policy a t ∈ PWAuth (PWOutside 7 2) i) ∧
      ∃ X : ℕ → PWReader 7 → ℝ,
        (∀ i, X 0 i = 0) ∧
        (∀ t i, X (t + 1) i =
          if PWDist (policy a t) i % 2 = 1 then max 0 (X t i - R) else X t i + 7) ∧
        (∀ t i, X t i ≤ B)

/-- Loads in units of 3.5 at recovery 10.5. -/
abbrev PWRecState := PWReader 7 → ℕ

/-- A break removes up to three units and work adds two. -/
def PWRecStep (x : PWRecState) (e : PWReader 7) : PWRecState :=
  fun i => if PWDist e i % 2 = 1 then x i - 3 else x i + 2

/-- Every prefix of the holder sequence, including the empty prefix,
leaves all loads at most c. -/
def PWRecSafe (x : PWRecState) (w : List (PWReader 7)) (c : ℕ) : Prop :=
  match w with
  | [] => ∀ i, x i ≤ c
  | e :: u => (∀ i, x i ≤ c) ∧ PWRecSafe (PWRecStep x e) u c

/-- Closure conditions at dates when a request is possible, starting
from zero at scaled capacity six. -/
def PWRecGame (W : PWRecState → Prop) : Prop :=
  W 0 ∧ ∀ x, W x →
    (∀ i, x i ≤ 4) ∧
    (∃ e, W (PWRecStep x e)) ∧
    (∀ f ∈ PWOutside 7 2, ∃ u : List (PWReader 7),
      u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧ W ((f :: u).foldl PWRecStep x))

end ProtectiveWithdrawal.Cards
