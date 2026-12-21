module

public import ProtectiveWithdrawal.Cards.Definitions.D_frontier_v1
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3. The two lists of candidate bounds for stage eleven give
lower box unions of the indicated sizes. Testing the corners against the
iteration is a separate step. -/
def T_small_boxes : Prop :=
  Nat.card {x : Fin 15 → ℕ // ∃ b ∈ PWPos11.flatten,
    ∀ i, x i ≤ ((b >>> (5*i.val)) &&& 31)} = 128948 ∧
  Nat.card {x : Fin 15 → ℕ // ∃ b ∈ PWNeg11.flatten,
    ∀ i, x i ≤ ((b >>> (5*i.val)) &&& 31)} = 30517449177

end ProtectiveWithdrawal.Cards
