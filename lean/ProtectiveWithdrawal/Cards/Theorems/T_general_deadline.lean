module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendices B.1 and B.2. With at least three workers or refusal spacing
at least two, every feasible capacity supports all nonnegative rates through
the threshold. For some positive m and T = 2Lm the same causal policy meets
the common deadline (4m + n + 1)T and the return deadline 2T − 1. -/
def T_general_deadline : Prop :=
  ∀ (k g L : ℕ) (A : PWReader k → Finset (PWReader k)) (B rate : ℝ),
    1 ≤ k → 3 ≤ g → 1 ≤ L → (2 ≤ k ∨ 2 ≤ L) →
    PWAllowable A → PWFeasible g Finset.univ A B →
    0 ≤ rate → rate ≤ (k : ℝ) + 1 - 1 / (2 * (L : ℝ)) →
    ∃ m : ℕ, 1 ≤ m ∧
      let T := 2 * L * m
      let D := (4 * m + (2 * k + 1) + 1) * T
      1 ≤ D ∧ ∃ p : PWTaskPolicy k, PWSchedule 2 g (some L) A B rate (PWExact D) p ∧
        ∀ a r, PWLegal g Finset.univ a → PWLegal L Finset.univ r → PWOffered r (p a r) →
          ∀ i, PWExact (2 * T - 1) (PWReturned r i) (fun t => (p a r t).back i)

end ProtectiveWithdrawal.Cards
