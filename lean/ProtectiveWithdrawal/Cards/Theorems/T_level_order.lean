module

public import ProtectiveWithdrawal.Cards.Definitions.D_stages_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3. A masked code passing the capacity-four test represents
a state in the cube. At every level, acceptance of its orbit representative
implies acceptance of any valid code below any symmetry of that state. -/
def T_level_order : Prop :=
  let ok := fun z : ℕ => (z &&& (7 * PWOnes)) = z ∧ PWPackedWithin z 4 = true
  let syms := fun z => [z, PWSpin z, PWSpin (PWSpin z), PWFlip z,
    PWSpin (PWFlip z), PWSpin (PWSpin (PWFlip z))]
  (∀ z, ok z → ∃ x : PWRecState, (∀ i, x i ≤ 4) ∧ PWPack x = z) ∧
    ∀ (j z b t : ℕ), ok z → ok b → t ∈ syms z → PWPackedGE t b = true →
      PWLevel j (PWOrbit z) → PWLevel j b

end ProtectiveWithdrawal.Cards
