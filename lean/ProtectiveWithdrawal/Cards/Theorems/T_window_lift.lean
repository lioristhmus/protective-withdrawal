module

public import ProtectiveWithdrawal.Cards.Definitions.D_eligibility_v1
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- If every window contains an authorized name, a single causal policy
honors all legal requests. On each legal input its holders give both
reflected loads from zero and auxiliary loads without lost recovery,
each bounded by 4k + 1. -/
def T_window_lift : Prop :=
  ∀ (k g : ℕ) (A : PWReader k → Finset (PWReader k)),
    1 ≤ k → 3 ≤ g → PWAllowable A → PWWindow g A →
    ∃ policy : PWPolicy k, PWCausal policy ∧
      ∀ a, PWLegal g Finset.univ a →
        (∀ t i, a t = some i → policy a t ∈ A i) ∧
        (∃ X, PWBoundedLoads (policy a) X ↑(4 * k + 1 : ℕ)) ∧
        ∃ Y : ℕ → PWReader k → ℕ,
          (∀ t i, Y (t + 1) i +
            (if PWDist (policy a t) i % 2 = 1 then 2 * k + 1 else 0) = Y t i + k) ∧
          (∀ t i, Y t i ≤ 4 * k + 1)

end ProtectiveWithdrawal.Cards
