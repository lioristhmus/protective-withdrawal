module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- On an odd cycle, characterize every equilibrium with fixed offers and
count breaks and covered workers in any safe roster. For each reader the
load from zero is the attained maximum over suffixes, expressed by moving
the recovery term to the other side. Without requests, daily equilibria
can respect a common real capacity exactly when it is at least 2k.
In every roster, true means work and false means a break. -/
def T_public_model : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (allowance : ℝ), 1 / 2 < allowance →
    let Reader := Fin (2 * k + 1)
    let pred (i : Reader) : Reader :=
      ⟨if i.val = 0 then 2 * k else i.val - 1, by split <;> omega⟩
    let dist (e i : Reader) :=
      if e.val ≤ i.val then i.val - e.val else i.val + (2 * k + 1) - e.val
    let cost (holder : Option Reader) (i : Reader) (a : Reader → Bool) : ℝ :=
      if a i = true then
        if holder = some i then 1 / 2 - allowance else 1 / 2
      else if a (pred i) = true then 0 else 1
    let optimal (holder : Option Reader) (s : Reader → Bool) :=
      ∀ i (t : Bool), cost holder i s ≤ cost holder i (Function.update s i t)
    (∀ (holder : Option Reader) (s : Reader → Bool),
      (optimal holder s ↔ ∃ e, holder = some e ∧ ∀ i, s i = false ↔ dist e i % 2 = 1) ∧
      (optimal holder s → ∀ i, (s i = true ∨ s (pred i) = true) ∧
        ((s i = true ∧ s (pred i) = true) ↔ holder = some i))) ∧
    (∀ s : Reader → Bool, (∀ i, s i = true ∨ s (pred i) = true) →
      let z : ℕ := ∑ i : Reader, if s i = false then 1 else 0
      let c : ℕ := ∑ i : Reader, if s i = true ∧ s (pred i) = true then 1 else 0
      2 * z + c = 2 * k + 1 ∧ (c ≤ 2 → z = k ∧ c = 1)) ∧
    (∀ (s : ℕ → Reader → Bool) (X : ℕ → Reader → ℕ),
      (∀ i, X 0 i = 0) →
      (∀ t i, X (t + 1) i = X t i + k - (if !s t i then 2 * k + 1 else 0)) →
      ∀ i : Reader,
        let breaks (a T : ℕ) :=
          ∑ j ∈ Finset.range (T - a), if !s (a + j) i then 1 else 0
        ∀ T : ℕ, (∀ a ≤ T, k * (T - a) ≤ X T i + (2 * k + 1) * breaks a T) ∧
          ∃ a ≤ T, k * (T - a) = X T i + (2 * k + 1) * breaks a T) ∧
    (∀ B : ℝ,
      (∃ (holder : ℕ → Option Reader) (s : ℕ → Reader → Bool) (X : ℕ → Reader → ℕ),
        (∀ t, optimal (holder t) (s t)) ∧
        (∀ i, X 0 i = 0) ∧
        (∀ t i, X (t + 1) i = X t i + k - (if !s t i then 2 * k + 1 else 0)) ∧
        (∀ t i, (X t i : ℝ) ≤ B)) ↔ ((2 * k : ℕ) : ℝ) ≤ B)

end ProtectiveWithdrawal.Cards
