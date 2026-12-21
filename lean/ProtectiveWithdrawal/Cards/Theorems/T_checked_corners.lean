module

public import ProtectiveWithdrawal.Cards.Definitions.D_stages_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_frontier_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3. At stages eleven and ten all four lists encode points
in the cube. The positive corners pass the corresponding stage test and
the reflections of the negative corners fail it, in orbit coordinates. -/
def T_checked_corners : Prop :=
  let valid := fun b => ∃ x : PWRecState, (∀ i, x i ≤ 4) ∧ PWPack x = b
  ((∀ b ∈ PWPos11.flatten, valid b ∧ PWLevel 11 (PWOrbit b)) ∧
    (∀ b ∈ PWNeg11.flatten, valid b ∧ ¬ PWLevel 11 (PWOrbit (4 * PWOnes - b)))) ∧
  ((∀ b ∈ PWPos10.flatten, valid b ∧ PWLevel 10 (PWOrbit b)) ∧
    (∀ b ∈ PWNeg10.flatten, valid b ∧ ¬ PWLevel 10 (PWOrbit (4 * PWOnes - b))))

end ProtectiveWithdrawal.Cards
