module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Shift counts for scheduling. Each roster has k+1 workers. On bounded
paths the errors in n times each interval count are at most B above and
(n-1)B below the nominal total. With the window condition, a single causal
policy respects the requests and achieves error at most 4k+1 on both sides.
The full pool satisfies the three-position test. For three readers any
feasible capacity requires the window condition and is at least five. -/
def T_shift_freq : Prop :=
  (∀ k : ℕ, 1 ≤ k →
    (∀ e : PWReader k, (PWActive e).card = k + 1) ∧
    (∀ (B : ℝ) (e : ℕ → PWReader k) (X : ℕ → PWReader k → ℕ), PWBoundedLoads e X B →
      ∀ (i : PWReader k) (s t : ℕ),
        let W : ℕ := ∑ d ∈ Finset.Ico s (s + t), if i ∈ PWActive (e d) then 1 else 0
        let n : ℝ := (2 * k + 1 : ℕ)
        let w : ℝ := (k + 1 : ℕ)
        n * W ≤ w * t + B ∧ w * t ≤ n * W + (n - 1) * B) ∧
    (∀ g : ℕ, 3 ≤ g → ∀ A : PWReader k → Finset (PWReader k),
      PWAllowable A → PWWindow g A →
        ∃ p : PWPolicy k, PWCausal p ∧
          ∀ a, PWLegal g Finset.univ a →
            (∀ t i, a t = some i → p a t ∈ A i) ∧
            (∃ X, PWBoundedLoads (p a) X ↑(4 * k + 1 : ℕ)) ∧
            ∀ (i : PWReader k) (s t : ℕ),
              let W : ℕ := ∑ d ∈ Finset.Ico s (s + t), if i ∈ PWActive (p a d) then 1 else 0
              (2 * k + 1) * W ≤ (k + 1) * t + (4 * k + 1) ∧
              (k + 1) * t ≤ (2 * k + 1) * W + (4 * k + 1)) ∧
    (let A := PWAuth (Finset.univ : Finset (PWReader k))
     PWAllowable A ∧ PWWindow 3 A)) ∧
  (∀ g : ℕ, 3 ≤ g → ∀ (A : PWReader 1 → Finset (PWReader 1)) (B : ℝ),
    PWAllowable A → PWFeasible g Finset.univ A B → PWWindow g A ∧ 5 ≤ B)

end ProtectiveWithdrawal.Cards
