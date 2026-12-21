module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- On an odd cycle of at least three readers, a Boolean roster admits no
cost-reducing unilateral change precisely when there is a named allowance
holder and the readers on break are those at odd clockwise distance from
the holder. Every such roster is safe and the unique worker whose predecessor
works is the holder. The offer remains fixed under deviations. -/
def T_roster : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
    ∀ (holder : Option (Fin (2 * k + 1))) (allowance : ℝ), 1 / 2 < allowance →
    ∀ (s : Fin (2 * k + 1) → Bool),
      let pred (i : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
        ⟨if i.val = 0 then 2 * k else i.val - 1, by split <;> omega⟩
      let dist (e i : Fin (2 * k + 1)) :=
        if e.val ≤ i.val then i.val - e.val else i.val + (2 * k + 1) - e.val
      let cost : Fin (2 * k + 1) → (Fin (2 * k + 1) → Bool) → ℝ := fun i a =>
        if a i = true then
          if holder = some i then 1 / 2 - allowance else 1 / 2
        else if a (pred i) = true then 0 else 1
      let optimal := ∀ i (t : Bool), cost i s ≤ cost i (Function.update s i t)
      (optimal ↔ ∃ e, holder = some e ∧ ∀ i, s i = false ↔ dist e i % 2 = 1) ∧
      (optimal → ∀ i, (s i = true ∨ s (pred i) = true) ∧
        ((s i = true ∧ s (pred i) = true) ↔ holder = some i))

end ProtectiveWithdrawal.Cards
