module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- For a pool containing all outside readers, serving every requester in
each window of one block requires at least 3r names. The pools serving
all these windows with exactly 3r names are precisely those adding the
even residue of department j and the odd residue of department h, j ≤ h. -/
def T_window_class : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    ∀ S : Finset (PWReader k), PWOutside k a ⊆ S →
      (PWPoolWindow (2 * a + 1) S → 3 * r ≤ S.card) ∧
      ((PWPoolWindow (2 * a + 1) S ∧ S.card = 3 * r) ↔
        ∃ j h : ℕ, j ≤ h ∧ h < a ∧ S = PWPair k a j h)

end ProtectiveWithdrawal.Cards
