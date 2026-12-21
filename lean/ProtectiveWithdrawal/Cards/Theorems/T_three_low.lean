module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix B.3, rates through one. With three readers, every given feasible
causal roster supports a single causal policy at handover cost two, even with
daily refusals. It keeps the holder and hands every ordinary and returned
check to another worker on the very next date. -/
def T_three_low : Prop :=
  ∀ (g : ℕ) (A : PWReader 1 → Finset (PWReader 1)) (B rate : ℝ),
    3 ≤ g → PWAllowable A → 0 ≤ rate → rate ≤ 1 →
    ∀ w : PWPolicy 1, PWCausal w →
      (∀ a, PWLegal g Finset.univ a →
        (∀ t i, a t = some i → w a t ∈ A i) ∧
        ∃ X, PWBoundedLoads (w a) X B) →
      ∃ p : PWTaskPolicy 1, PWSchedule 2 g (some 1) A B rate (PWExact 1) p ∧
        ∀ a r t, (p a r t).holder = w a t ∧
          ∀ i, (p a r t).own i = 0 ∧
            (p a r (t + 1)).give i = (p a r t).first i - PWReturned r i t ∧
            (p a r (t + 1)).back i = PWReturned r i t

end ProtectiveWithdrawal.Cards
