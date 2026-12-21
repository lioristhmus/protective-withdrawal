module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Every nonempty even cycle admits a roster with exactly one worker
on each edge and no improving unilateral change without an allowance.
The action true means work, and false means a break. -/
def T_even : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
    let Reader := Fin (2 * k)
    let pred (i : Reader) : Reader :=
      ⟨if i.val = 0 then 2 * k - 1 else i.val - 1, by split <;> omega⟩
    let cost (i : Reader) (a : Reader → Bool) : ℝ :=
      if a i = true then 1 / 2 else if a (pred i) = true then 0 else 1
    ∃ s : Reader → Bool, (∀ i, s i = true ↔ s (pred i) = false) ∧
      ∀ i (t : Bool), cost i s ≤ cost i (Function.update s i t)

end ProtectiveWithdrawal.Cards
