module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Occurrences delayed by at most d from ordered L-spaced dates number at
most m in a window of length t if t+d ≤ m*L. In particular, a legal refusal
stream returns at most 2*m checks in each block of length 2*L*m. -/
def T_spacing : Prop :=
  (∀ (P : ℕ → Prop) [DecidablePred P] (c : ℕ → ℕ) (L d : ℕ),
    (∀ s, P s → c s ≤ s ∧ s ≤ c s + d) →
    (∀ s t, s < t → P s → P t → c s + L ≤ c t) →
    ∀ a t m : ℕ, t + d ≤ m * L →
      (∑ s ∈ Finset.Ico a (a + t), if P s then 1 else 0) ≤ m) ∧
  (∀ (k L m : ℕ), 1 ≤ L → ∀ r : PWStream k, PWLegal L Finset.univ r →
    ∀ j : ℕ, let T := 2 * L * m
    (∑ i, ∑ u ∈ Finset.range T, PWReturned r i (j * T + u)) ≤ 2 * m)

end ProtectiveWithdrawal.Cards
