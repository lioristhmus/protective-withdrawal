module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- On a cycle of r blocks of length g, three or more available names
in each length-g window require at least 3r names. Equality forces
exactly three in each window and membership determined by residue mod g.
Any pool determined by those residues has r times its first block's size. -/
def T_pool_blocks : Prop :=
  ∀ (k g r : ℕ), 1 ≤ g → 1 ≤ r → 2 * k + 1 = r * g →
    ∀ S : Finset (PWReader k),
      ((∀ t, 3 ≤ (PWWinSet S g t).card) →
        3 * r ≤ S.card ∧
        (S.card = 3 * r →
          (∀ t, (PWWinSet S g t).card = 3) ∧
          ∀ i : PWReader k, i ∈ S ↔ PWAt k (i.val % g) ∈ S)) ∧
      ((∀ i : PWReader k, i ∈ S ↔ PWAt k (i.val % g) ∈ S) →
        S.card = r * ((Finset.range g).filter fun d => PWAt k d ∈ S).card)

end ProtectiveWithdrawal.Cards
