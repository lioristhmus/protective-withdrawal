module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Balancing in Theorem 3.1. If every permitted requester has enough
eligible names, a single causal policy respects their requests and keeps
the prefix counts of all holders within two on every legal stream. -/
def T_greedy_count : Prop :=
  ∀ (k g : ℕ) (R : Finset (Fin (2 * k + 1)))
    (A : Fin (2 * k + 1) → Finset (Fin (2 * k + 1))),
    1 ≤ k → 3 ≤ g →
    let Stream := ℕ → Option (Fin (2 * k + 1))
    let legal (a : Stream) :=
      (∀ t i, a t = some i → i ∈ R) ∧
      (∀ s t, s < t → a s ≠ none → a t ≠ none → s + g ≤ t)
    (∀ i ∈ R, 2 * k + 1 ≤ g * (A i).card) →
      ∃ policy : Stream → ℕ → Fin (2 * k + 1),
        (∀ (a b : Stream) (t : ℕ), (∀ s ≤ t, a s = b s) → policy a t = policy b t) ∧
        ∀ a, legal a →
          (∀ t i, a t = some i → policy a t ∈ A i) ∧
          ∃ N : ℕ → Fin (2 * k + 1) → ℕ,
            (∀ e, N 0 e = 0) ∧
            (∀ t e, N (t + 1) e = N t e + (if policy a t = e then 1 else 0)) ∧
            (∀ t e f, N t e ≤ N t f + 2)

end ProtectiveWithdrawal.Cards
