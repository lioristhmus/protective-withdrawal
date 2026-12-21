module

public import ProtectiveWithdrawal.Cards.Definitions.D_barrier_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Test five quiet days at depth zero. At each further level also require
a quiet successor and a reply to holder four in each of three rotations,
continuing from the least orbit representative of each successor. -/
def PWLevel : ℕ → ℕ → Prop
  | 0, z => PWLive 5 z = true
  | j + 1, z => PWLive 5 z = true ∧
    (∃ b ∈ PWBumps, PWPackedWithin (PWPackedStep z b) 4 = true ∧
      PWLevel j (PWOrbit (PWPackedStep z b))) ∧
    ∀ q ∈ [z, PWSpin z, PWSpin (PWSpin z)], ∃ w ∈ PWTails, ∃ y,
      PWPlay q (PWBump 4 :: w) = some y ∧ PWLevel j (PWOrbit y)

end ProtectiveWithdrawal.Cards
