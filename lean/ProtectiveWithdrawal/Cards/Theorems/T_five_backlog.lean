module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendices B.2 and B.4. On every legal play of a single causal policy,
the two deadlines and the personal queue bound hold together. No ordinary
checks are handed over. The bound counts arrivals less completed checks
strictly before each date. The general policy preserves the given roster.
The five-reader instance has deadlines 24 and 19 and bound seven. -/
def T_five_backlog : Prop :=
  (∀ (k L : ℕ) (B : ℝ), 1 ≤ k → 1 ≤ L → (2 ≤ k ∨ 2 ≤ L) →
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
            ∀ i, PWExact (2 * T - 1) (PWReturned r i) (fun t => (p a r t).back i) ∧
              (∀ t, (p a r t).give i = 0) ∧
              ∀ b, PWSum (fun t => (p a r t).first i - PWReturned r i t) b -
                PWSum (fun t => (p a r t).own i + (p a r t).give i) b ≤ 4 * m + n) ∧
  (let A := PWAuth (Finset.univ : Finset (PWReader 2))
   ∃ p : PWTaskPolicy 2, PWSchedule 2 3 (some 5) A 9 (29 / 10) (PWExact 24) p ∧
     ∀ a r, PWLegal 3 Finset.univ a → PWLegal 5 Finset.univ r → PWOffered r (p a r) →
       ∀ i, PWExact 19 (PWReturned r i) (fun t => (p a r t).back i) ∧
         (∀ t, (p a r t).give i = 0) ∧
         ∀ b, PWSum (fun t => (p a r t).first i - PWReturned r i t) b -
           PWSum (fun t => (p a r t).own i + (p a r t).give i) b ≤ 7)

end ProtectiveWithdrawal.Cards
