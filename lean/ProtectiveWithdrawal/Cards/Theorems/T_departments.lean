module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.1. A triple covers every requester exactly when its gaps
are all odd. Keeping the outsiders and any one whole department preserves
the minimum capacity at spacing 2a+1. With only outsiders, each reader has
one of the two indicated counts and cannot be guaranteed recurring requests
at this spacing. Spacing requests by a full turn restores the minimum for
all readers and in particular permits any single request. -/
def T_departments : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ S : Finset (PWReader k), S.card = 3 →
    (PWPoolCount 1 S ↔ PWOddGaps S)) ∧
  (∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    (∀ S : Finset (PWReader k), PWOutside k a ⊆ S →
      (∃ j, j < a ∧ PWDept k a j ⊆ S) →
      PWMinimum (2 * a + 1) Finset.univ (PWAuth S) ↑(4 * k + 1 : ℕ)) ∧
    ((∀ i : PWReader k,
      ((PWAuth (PWOutside k a) i).card = r / 2 ∨
        (PWAuth (PWOutside k a) i).card = r / 2 + 1) ∧
      ¬ ∃ B : ℝ, PWFeasible (2 * a + 1) {i} (PWAuth (PWOutside k a)) B) ∧
      PWMinimum (2 * k + 1) Finset.univ (PWAuth (PWOutside k a)) ↑(4 * k + 1 : ℕ)))

end ProtectiveWithdrawal.Cards
