module

public import ProtectiveWithdrawal.Cards.Definitions.D_frontier_v1
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3. The two lists of candidate bounds for stage ten give
lower box unions of the indicated sizes. Testing the corners against the
iteration is a separate step. -/
def T_wide_boxes : Prop :=
  Nat.card {x : Fin 15 → ℕ // ∃ b ∈ PWPos10.flatten,
    ∀ i, x i ≤ ((b >>> (5*i.val)) &&& 31)} = 30181884 ∧
  Nat.card {x : Fin 15 → ℕ // ∃ b ∈ PWNeg10.flatten,
    ∀ i, x i ≤ ((b >>> (5*i.val)) &&& 31)} = 30487396241

end ProtectiveWithdrawal.Cards
