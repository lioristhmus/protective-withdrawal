module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Section 6.2, after Open Question 6.2. If a handover consumes one slot,
every given feasible causal roster admits a causal schedule at rate k+1
with deadline one. It keeps the same holder and assigns one new claim
per worker on every date. -/
def T_one_slot : Prop :=
  ∀ (k g : ℕ) (A : PWReader k → Finset (PWReader k)) (B : ℝ) (L : ℕ),
    1 ≤ k → 3 ≤ g → PWAllowable A → 1 ≤ L →
    ∀ w : PWPolicy k, PWCausal w →
      (∀ a, PWLegal g Finset.univ a →
        (∀ t i, a t = some i → w a t ∈ A i) ∧
        ∃ X, PWBoundedLoads (w a) X B) →
      ∃ p : PWTaskPolicy k, PWSchedule 1 g (some L) A B ↑(k + 1 : ℕ) (PWExact 1) p ∧
        ∀ a r t, (p a r t).holder = w a t ∧
          ∀ i, (p a r t).first i = if i ∈ PWActive (w a t) then 1 else 0

end ProtectiveWithdrawal.Cards
