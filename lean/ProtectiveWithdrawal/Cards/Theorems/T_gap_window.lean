module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- A cyclic window hits the allowed names at every starting position
exactly when each requester has a largest successive clockwise gap of at
most its length. The empty set has no finite largest gap, and a singleton
has largest gap one full turn. The equivalence includes zero-length windows. -/
def T_gap_window : Prop :=
  ∀ k : ℕ,
    let gap := fun (S : Finset (PWReader k)) (d : ℕ) =>
      0 < d ∧ d ≤ 2 * k + 1 ∧ ∃ t : ℕ, PWAt k t ∈ S ∧ PWAt k (t + d) ∈ S ∧
        ∀ j : ℕ, 0 < j → j < d → PWAt k (t + j) ∉ S
    let largest := fun S l => gap S l ∧ ∀ d, gap S d → d ≤ l
    (∀ (g : ℕ) (A : PWReader k → Finset (PWReader k)),
      PWWindow g A ↔ ∀ i, ∃ l, largest (A i) l ∧ l ≤ g) ∧
    (¬ ∃ l, largest ∅ l) ∧
    (∀ (x : PWReader k) (l : ℕ), largest {x} l ↔ l = 2 * k + 1) ∧
    ∀ A : PWReader k → Finset (PWReader k), ¬ PWWindow 0 A

end ProtectiveWithdrawal.Cards
