module

public import ProtectiveWithdrawal.Cards.Definitions.D_mechanism_v1
public import Mathlib.Order.Bounds.Defs

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Section 5.1. For the fifteen readers, both offer rules without a
minimality requirement have the same sharp deadline test and least
deadline three at discount 9/10. In general the smallest inclusion-minimal
success has size 2r. When a ≥ 4r − 2 the largest has size 4r − 2. -/
def T_offer_examples : Prop :=
  (∀ δ : ℝ, 0 < δ → δ < 1 → ∀ H : ℕ,
    (PWDelayOK 7 2 3 PWOfferMode.whole false δ H ↔ 24 * δ ^ H ≤ 18) ∧
    (PWDelayOK 7 2 3 PWOfferMode.individual false δ H ↔ 24 * δ ^ H ≤ 18)) ∧
  IsLeast {H | PWDelayOK 7 2 3 PWOfferMode.whole false (9 / 10) H} 3 ∧
  IsLeast {H | PWDelayOK 7 2 3 PWOfferMode.individual false (9 / 10) H} 3 ∧
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    let sizes := {n : ℕ | ∃ S : Finset (PWReader k),
      S ⊆ PWNames k a ∧ PWMinimalList a S ∧ S.card = n}
    IsLeast sizes (2 * r) ∧ (PWWidth r ≤ a → IsGreatest sizes (4 * r - 2))

end ProtectiveWithdrawal.Cards
