module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- With a fixed offer to at most one reader, no unilateral change lowers net cost
if and only if each reader works exactly when the predecessor rests or the reader
holds the offer. The predecessor must be distinct from the reader.

This uses the all-strategies version of Tau Ceti's `IsPureNashEquilibrium`:
reversing the utility comparison gives the cost comparison for every update.
See https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/GameTheory/PureNash.lean -/
def T_best_response : Prop :=
  ∀ (I : Type) [DecidableEq I] (pred : I → I), (∀ i, pred i ≠ i) →
    ∀ (holder : Option I) (allowance : ℝ), 1 / 2 < allowance →
    ∀ (s : I → Bool),
      let cost : I → (I → Bool) → ℝ := fun i a =>
        if a i = true then
          if holder = some i then 1 / 2 - allowance else 1 / 2
        else if a (pred i) = true then 0 else 1
      (∀ i (t : Bool), cost i s ≤ cost i (Function.update s i t)) ↔
        ∀ i, s i = true ↔ s (pred i) = false ∨ holder = some i

end ProtectiveWithdrawal.Cards
