module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- On an odd cycle, giving every reader at least r eligible holders
requires a pool of at least 2r+1 names. At that size the count condition
is equivalent to all cyclic gaps being odd. For r = 1 this is the triple
test in Appendix A.1. The general count criterion is used in A.2. -/
def T_odd_pool : Prop :=
  ∀ (k r : ℕ), 1 ≤ k → 1 ≤ r → ∀ S : Finset (PWReader k),
    (PWPoolCount r S → 2 * r + 1 ≤ S.card) ∧
    (S.card = 2 * r + 1 → (PWPoolCount r S ↔ PWOddGaps S))

end ProtectiveWithdrawal.Cards
