module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Block assignments for B.2 and B.4. Given each reader's double quota and
a flag requiring one mark per reader, a single causal policy fills all quotas
if every reader has at least as many eligible days as the total quota.
At most one mark or double is issued per day, to an eligible reader.
With no marks and at most one double, the double uses its reader's first
eligible day. The first component reports marks, the second doubles. -/
def T_tokens : Prop :=
  ∀ (n T : ℕ) (b : Fin n → ℕ) (mark : Bool),
    ∃ p : (ℕ → Finset (Fin n)) → ℕ → Option (Fin n) × Option (Fin n),
      (∀ e e' t, (∀ s ≤ t, e s = e' s) → p e t = p e' t) ∧
      ∀ e, (∀ i : Fin n, (∑ j, b j) + (if mark then n else 0) ≤
        ∑ t ∈ Finset.range T, if i ∈ e t then 1 else 0) →
        (∀ t < T, ((p e t).1 = none ∨ (p e t).2 = none) ∧
          (∀ i, (p e t).1 = some i → i ∈ e t) ∧
          (∀ i, (p e t).2 = some i → i ∈ e t)) ∧
        (∀ i, (∑ t ∈ Finset.range T, if (p e t).1 = some i then 1 else 0) =
          (if mark then 1 else 0)) ∧
        (∀ i, (∑ t ∈ Finset.range T, if (p e t).2 = some i then 1 else 0) = b i) ∧
        (mark = false → (∑ i, b i) ≤ 1 → ∀ t < T, ∀ i,
          (p e t).2 = some i → ∀ s < t, i ∉ e s)

end ProtectiveWithdrawal.Cards
