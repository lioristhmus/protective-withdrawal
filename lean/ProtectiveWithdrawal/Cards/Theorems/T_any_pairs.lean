module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.2. Choose any (r+1)/2 outside names. Adding the next two
clockwise positions after each selected name gives exactly r+1 new names.
The resulting pool has odd gaps and restores finite capacity with the
fewest possible additions among pools retaining the outside readers. -/
def T_any_pairs : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 →
    2 * k + 1 = r * (2 * a + 1) →
    let O := PWOutside k a
    let good := fun S : Finset (PWReader k) =>
      ∃ B, PWFeasible (2 * a + 1) Finset.univ (PWAuth S) B
    (∃ X ⊆ O, X.card = (r + 1) / 2) ∧
    ∀ X ⊆ O, X.card = (r + 1) / 2 →
      let added := (X.image fun x => PWAt k (x.val + 1)) ∪
        (X.image fun x => PWAt k (x.val + 2))
      let S := O ∪ added
      S \ O = added ∧ added.card = r + 1 ∧ S.card = 2 * r + 1 ∧
      PWOddGaps S ∧ good S ∧
      ∀ U, O ⊆ U → good U → added.card ≤ (U \ O).card

end ProtectiveWithdrawal.Cards
