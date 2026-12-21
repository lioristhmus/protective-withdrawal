module

public import ProtectiveWithdrawal.Cards.Definitions.D_box_count_v1
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- An accepted diagram counts the union of the boxes below the given
corners, reading d five-bit coordinates from the low end of each code. -/
def T_box_count : Prop :=
  ∀ (boxes : List ℕ) (d : ℕ) (graph : List (List (List ℕ))) (count : ℕ),
    graph.length = d → PWBoxCheck boxes graph count = true →
    Nat.card {x : Fin d → ℕ // ∃ b ∈ boxes, ∀ i, x i ≤ ((b >>> (5*i.val)) &&& 31)} = count

end ProtectiveWithdrawal.Cards
