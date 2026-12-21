module

public import ProtectiveWithdrawal.Cards.Definitions.D_packed_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- In the scaled model of Appendix A.3, zero packs to zero and the
packed adjustment agrees with the load update on inputs bounded by six.
The capacity and coordinatewise comparisons are exact for loads and
capacities up to eight, including the output of a single update. -/
def T_pack_proof : Prop :=
  PWPack 0 = 0 ∧
  (∀ x : PWRecState, (∀ i, x i ≤ 6) → ∀ e,
    PWPackedStep (PWPack x) (PWBump e) = PWPack (PWRecStep x e)) ∧
  (∀ x : PWRecState, (∀ i, x i ≤ 8) → ∀ c : ℕ, c ≤ 8 →
    (PWPackedWithin (PWPack x) c = true ↔ ∀ i, x i ≤ c)) ∧
  (∀ x y : PWRecState, (∀ i, x i ≤ 8) → (∀ i, y i ≤ 8) →
    (PWPackedGE (PWPack x) (PWPack y) = true ↔ ∀ i, y i ≤ x i))

end ProtectiveWithdrawal.Cards
