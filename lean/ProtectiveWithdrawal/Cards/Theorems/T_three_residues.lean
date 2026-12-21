module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- For the outside residue and two ordered lower residues, every window
of one block contains three names. All their successive gaps around the
full cycle are odd exactly when the lower residues are even then odd. -/
def T_three_residues : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    ∀ u v : ℕ, u < v → v < 2 * a →
      let S := Finset.univ.filter fun e : PWReader k =>
        e.val % (2 * a + 1) = 2 * a ∨ e.val % (2 * a + 1) = u ∨
        e.val % (2 * a + 1) = v
      ∀ t : ℕ, (PWWinSet S (2 * a + 1) t).card = 3 ∧
        (PWOddGaps (PWWinSet S (2 * a + 1) t) ↔ u % 2 = 0 ∧ v % 2 = 1)

end ProtectiveWithdrawal.Cards
