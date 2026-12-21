module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Figure 2. The seven indicated names suffice at finite capacity. Both
rows also include 8. Exchanging volunteer 11 for 5 changes reader 1's
largest gap from six to four, and lowers the minimum to 29. The gap is
the shortest window length giving a hit from every starting position. -/
def T_exchange : Prop :=
  let S : Finset (PWReader 7) := {0, 3, 4, 9, 10, 13, 14}
  let first := insert 11 (insert 8 S)
  let second := insert 5 (insert 8 S)
  let hits := fun (A : Finset (PWReader 7)) (g : ℕ) =>
    ∀ t : ℕ, ∃ d : ℕ, d < g ∧ PWAt 7 (t + d) ∈ A
  PWOddGaps S ∧
  (∃ B : ℝ, PWMinimum 5 Finset.univ (PWAuth S) B) ∧
  first ∩ PWDept 7 2 1 = {3, 8, 13} ∧
  second ∩ PWDept 7 2 1 = {3, 8, 13} ∧
  PWAuth first 1 = {0, 3, 9, 11, 13} ∧
  PWAuth second 1 = {0, 3, 5, 9, 13} ∧
  (∀ d : ℕ, d < 5 → PWAt 7 (4 + d) ∉ PWAuth first 1) ∧
  (∀ g : ℕ, hits (PWAuth first 1) g ↔ 6 ≤ g) ∧
  (∀ g : ℕ, hits (PWAuth second 1) g ↔ 4 ≤ g) ∧
  (∀ i : PWReader 7, i ∉ second ↔ i.val % 5 = 1 ∨ i.val % 5 = 2) ∧
  PWPoolWindow 5 second ∧
  (∃ B : ℝ, PWMinimum 5 Finset.univ (PWAuth first) B ∧ (↑(29 : ℕ) : ℝ) < B) ∧
  PWMinimum 5 Finset.univ (PWAuth second) ↑(29 : ℕ)

end ProtectiveWithdrawal.Cards
