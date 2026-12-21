module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Count necessity in Theorem 3.1. A single causal policy chooses the
allowance holder after seeing today's request. If it respects the sets
A and keeps all loads bounded by a common real capacity on every legal
stream from R, then each reader in R has enough authorized holders.
The implication holds even without restricting A to break providers. -/
def T_policy_count : Prop :=
  ∀ (k g : ℕ) (R : Finset (Fin (2 * k + 1)))
    (A : Fin (2 * k + 1) → Finset (Fin (2 * k + 1))),
    1 ≤ k → 3 ≤ g →
    let Stream := ℕ → Option (Fin (2 * k + 1))
    let legal (a : Stream) :=
      (∀ t i, a t = some i → i ∈ R) ∧
      (∀ s t, s < t → a s ≠ none → a t ≠ none → s + g ≤ t)
    let dist (e i : Fin (2 * k + 1)) :=
      if e.val ≤ i.val then i.val - e.val else i.val + (2 * k + 1) - e.val
    ∀ (policy : Stream → ℕ → Fin (2 * k + 1)) (B : ℝ),
      (∀ (a b : Stream) (t : ℕ), (∀ s ≤ t, a s = b s) → policy a t = policy b t) →
      (∀ a, legal a →
        (∀ t i, a t = some i → policy a t ∈ A i) ∧
        ∃ X : ℕ → Fin (2 * k + 1) → ℕ,
          (∀ i, X 0 i = 0) ∧
          (∀ t i, X (t + 1) i = X t i + k -
            (if dist (policy a t) i % 2 = 1 then 2 * k + 1 else 0)) ∧
          (∀ t i, (X t i : ℝ) ≤ B)) →
      ∀ i ∈ R, 2 * k + 1 ≤ g * (A i).card

end ProtectiveWithdrawal.Cards
