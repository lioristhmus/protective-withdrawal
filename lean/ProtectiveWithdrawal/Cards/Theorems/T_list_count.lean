module

public import ProtectiveWithdrawal.Cards.Definitions.D_offers_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendices D and D.1. Uniformly over reports of departmental names,
the number of available minimal lists is at most M = C a^K, and the
number lost on deleting one name is at most M / (2^(4r) a).
The same constant C depends only on r. -/
def T_list_count : Prop :=
  ∀ r : ℕ, 3 ≤ r → r % 2 = 1 → ∃ C : ℝ, 2 ≤ C ∧
    ∀ k a : ℕ, 1 ≤ k → 2 ≤ a → 2 * k + 1 = r * (2 * a + 1) →
      let M := C * (a : ℝ) ^ PWWidth r
      let s := fun A : Finset (PWReader k) => ((PWLists a true A).card : ℝ)
      ∀ A : Finset (PWReader k), A ⊆ PWNames k a →
        s A ≤ M ∧ ∀ e ∈ A, s A - s (A.erase e) ≤ M / ((2 : ℝ) ^ (4 * r) * (a : ℝ))

end ProtectiveWithdrawal.Cards
