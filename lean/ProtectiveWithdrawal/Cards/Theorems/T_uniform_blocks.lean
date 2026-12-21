module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendices B.1 and B.2. Choose the block parameter once from the
number of readers, refusal spacing and capacity. For every feasible
roster policy and rate through the threshold, one schedule keeps that
roster and achieves both the common deadline and the return deadline. -/
def T_uniform_blocks : Prop :=
  ∀ (k L : ℕ) (B : ℝ), 1 ≤ k → 1 ≤ L → (2 ≤ k ∨ 2 ≤ L) →
    ∃ m : ℕ, 1 ≤ m ∧
      let n := 2 * k + 1
      let T := 2 * L * m
      let D := (4 * m + n + 1) * T
      1 ≤ D ∧ (n : ℝ) * n + (n - 1 : ℝ) * B < (L : ℝ) * m ∧
      ∀ (g : ℕ) (A : PWReader k → Finset (PWReader k)) (rate : ℝ) (w : PWPolicy k),
        3 ≤ g → PWAllowable A → PWCausal w →
        (∀ a, PWLegal g Finset.univ a →
          (∀ t i, a t = some i → w a t ∈ A i) ∧ ∃ X, PWBoundedLoads (w a) X B) →
        0 ≤ rate → rate ≤ (k : ℝ) + 1 - 1 / (2 * (L : ℝ)) →
        ∃ p : PWTaskPolicy k, PWSchedule 2 g (some L) A B rate (PWExact D) p ∧
          ∀ a r, PWLegal g Finset.univ a → PWLegal L Finset.univ r → PWOffered r (p a r) →
            (∀ t, (p a r t).holder = w a t) ∧
            ∀ i, PWExact (2 * T - 1) (PWReturned r i) (fun t => (p a r t).back i)

end ProtectiveWithdrawal.Cards
