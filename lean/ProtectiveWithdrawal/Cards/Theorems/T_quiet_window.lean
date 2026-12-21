module

public import ProtectiveWithdrawal.Cards.Definitions.D_eligibility_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Necessity in §3.2 on an exact quiet tail. Assume every load remains
in the interior, and for each start and requester an exact path from
that state serves the request and is interior again g days later.
If capacity is at most 4k+1, equality and the cyclic window test follow. -/
def T_quiet_window : Prop :=
  ∀ (k g : ℕ) (A : PWReader k → Finset (PWReader k)) (B : ℝ),
    1 ≤ k → 3 ≤ g → B ≤ ((4 * k + 1 : ℕ) : ℝ) →
    let interior (x : PWReader k → ℕ) := ∀ i, k+1 ≤ x i ∧ ((x i + k : ℕ) : ℝ) ≤ B
    let exactPath (h : ℕ → PWReader k) (X : ℕ → PWReader k → ℕ) :=
      ∀ t i, X (t+1) i + (if PWDist (h t) i % 2 = 1 then 2*k+1 else 0) = X t i + k
    (∃ h X, exactPath h X ∧ (∀ t, interior (X t)) ∧
      ∀ t i, ∃ q Y, q 0 ∈ A i ∧ Y 0 = X t ∧ exactPath q Y ∧ interior (Y g)) →
    B = ((4 * k + 1 : ℕ) : ℝ) ∧ PWWindow g A

end ProtectiveWithdrawal.Cards
