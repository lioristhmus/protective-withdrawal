module

public import ProtectiveWithdrawal.Cards.Definitions.D_wide_v1
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- With either child order, checked masks, leaves, transitions and root
certify the size of the union of the fifteen-dimensional boxes. -/
def T_wide_count : Prop :=
  ∀ (boxes : List ℕ) (w : ℕ) (neg : Bool) (m : ℕ → List (ℕ × ℕ))
      (edge tab : ℕ → List (List ℕ)) (count : ℕ),
    w = boxes.length → PWWideMasks boxes m → PWWideLeaves neg w (tab 15) →
    (∀ i < 15, PWWideStep neg w (m i) (edge i) (tab (i+1)) (tab i)) →
    PWWideRoot w (tab 0) count = true →
    Nat.card {x : Fin 15 → ℕ // ∃ b ∈ boxes, ∀ i, x i ≤ ((b >>> (5*i.val)) &&& 31)} = count

end ProtectiveWithdrawal.Cards
