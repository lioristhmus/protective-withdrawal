module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.2. Splitting a pool into blocks preserves the total number of
names. Retaining every original name means retaining each block's last
position. Under that condition the odd-gap test is local to each block. -/
def T_split_gaps : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 →
    2 * k + 1 = r * (2 * a + 1) →
    ∃ split : Finset (PWReader k) ≃ (Fin r → Finset (PWReader a)),
      ∀ S, S.card = (∑ j, (split S j).card) ∧
        (PWOutside k a ⊆ S ↔ ∀ j, PWAt a (2 * a) ∈ split S j) ∧
        (PWOutside k a ⊆ S → (PWOddGaps S ↔ ∀ j, PWOddGaps (split S j)))

end ProtectiveWithdrawal.Cards
