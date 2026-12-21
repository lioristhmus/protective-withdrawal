module

public import ProtectiveWithdrawal.Cards.Definitions.D_eligibility_v1
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- With every reader allowed to ask, a feasible policy yields an infinite
path without discarded recovery, with all loads in [k+1,B-k]. From every
state of this path and for each requester there is a path with the same
exact updates serving that reader first and in the interval again at g. -/
def T_quiet_tail : Prop :=
  ∀ (k g : ℕ) (A : PWReader k → Finset (PWReader k)) (B : ℝ),
    1 ≤ k → 3 ≤ g → PWAllowable A → PWFeasible g Finset.univ A B →
    let interior (x : PWReader k → ℕ) := ∀ i, k + 1 ≤ x i ∧ ((x i + k : ℕ) : ℝ) ≤ B
    let exactPath (h : ℕ → PWReader k) (X : ℕ → PWReader k → ℕ) :=
      ∀ t i, X (t + 1) i + (if PWDist (h t) i % 2 = 1 then 2 * k + 1 else 0) = X t i + k
    ∃ h X, exactPath h X ∧ (∀ t, interior (X t)) ∧
      ∀ t i, ∃ (q : ℕ → PWReader k) (Y : ℕ → PWReader k → ℕ),
        q 0 ∈ A i ∧ Y 0 = X t ∧ exactPath q Y ∧ interior (Y g)

end ProtectiveWithdrawal.Cards
