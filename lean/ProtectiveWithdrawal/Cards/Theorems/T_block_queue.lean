module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Interval estimates in Appendices B.2 and B.4 for one reader. A and S
are ordinary arrivals and services, R and H returns and their reservations,
and z counts double readings. Assume daily capacity bounds, blockwise
matching and the alternation inequality on complete source blocks.
One ordinary service per block gives the general deadline. For five readers,
if no return precedes a double in its block and each 24 days supply at
least seven ordinary services, both queues have deadline 24. -/
def T_block_queue : Prop :=
  ∀ T m n : ℕ, 0 < T → 1 ≤ n → ∀ A S R H z : ℕ → ℕ,
    let G := fun (f : ℕ → ℕ) j => ∑ u ∈ Finset.range T, f (j * T + u)
    (∀ t, A t + R t ≤ S t + 2 * z t) →
    (∀ t, S t ≤ 1) →
    G z 0 = 0 →
    (∀ j, G H (j + 1) = G R j ∧ G z (j + 1) ≤ m) →
    (∀ a b, a ≤ b →
      2 * (∑ j ∈ Finset.Ico a b, G z (j + 1)) ≤
        (∑ j ∈ Finset.Ico a b, G R j) + (n - 1)) →
    ((∀ j, 1 ≤ G S j) →
      let D := (4 * m + n + 1) * T
      PWCover D R H ∧ PWCover D A S) ∧
    (T = 10 → m = 1 → n = 5 →
      (∀ j u, u < T → 0 < z (j * T + u) → ∀ v < u, R (j * T + v) = 0) →
      (∀ a, 7 ≤ ∑ t ∈ Finset.Ico a (a + 24), S t) →
      PWCover 24 R H ∧ PWCover 24 A S)

end ProtectiveWithdrawal.Cards
