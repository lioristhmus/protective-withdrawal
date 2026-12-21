module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- For a finite alphabet of weights at most a, with b t letters of weight t,
the coefficient at s of the r-th power counts words of total weight s.
If weights zero and one both occur, every weight up to r occurs. -/
def T_block_weight : Prop :=
  ∀ (α : Type) [Fintype α] (w : α → ℕ) (a : ℕ) (b : ℕ → ℕ),
    (∀ x, w x ≤ a) →
    (∀ t, Nat.card {x : α // w x = t} = b t) →
    ∀ r s : ℕ,
      Nat.card {f : Fin r → α // (∑ j, w (f j)) = s} =
        ((∑ t ∈ Finset.range (a + 1),
          Polynomial.C (b t) * Polynomial.X ^ t : Polynomial ℕ) ^ r).coeff s ∧
      (0 < b 0 → 0 < b 1 → s ≤ r →
        0 < Nat.card {f : Fin r → α // (∑ j, w (f j)) = s})

end ProtectiveWithdrawal.Cards
