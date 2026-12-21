module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Section 6.1. At full intake without refusals, on every legal play
handovers plus idle slots through any prefix equal its pending checks,
at most four rounds of intake when the deadline is four, and at most D
rounds for any positive deadline D. A single causal policy achieves four
with one claim per shift, checking the preceding shift's claim on return.
Every reader works at least once in each four consecutive rounds. -/
def T_second_question : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let A := PWAuth (Finset.univ : Finset (PWReader k))
    let B : ℝ := (4 * k + 1 : ℕ)
    let w := k + 1
    (∀ D : ℕ, 1 ≤ D → ∀ a r d, PWLegal 3 Finset.univ a → PWRefusals none r →
      PWPath 2 A B ↑w (PWExact D) a r d → ∀ T : ℕ,
        let first := PWSum (fun t => ∑ i, (d t).first i) T
        let checks := PWSum (fun t => ∑ i, ((d t).own i + (d t).give i + (d t).back i)) T
        let handovers := PWSum (fun t => ∑ i, ((d t).give i + (d t).back i)) T
        let used := first + checks + handovers
        let idle := 2 * (w * T) - used
        let pending := first - checks
        first = w * T ∧ checks ≤ first ∧ used ≤ 2 * (w * T) ∧
          handovers + idle = pending ∧ pending ≤ w * D) ∧
    ∃ p : PWTaskPolicy k, PWSchedule 2 3 none A B ↑w (PWExact 4) p ∧
      ∀ a r, PWLegal 3 Finset.univ a → PWRefusals none r →
        let d := p a r
        (∀ t i, (d t).first i = (if i ∈ PWActive (d t).holder then 1 else 0) ∧
          (d t).own i = (if 0 < PWSum (fun u => (d u).first i) t then (d t).first i else 0) ∧
          (d t).give i = 0 ∧ (d t).back i = 0) ∧
        ∀ (i : PWReader k) (s : ℕ),
          1 ≤ ∑ t ∈ Finset.Ico s (s + 4), if i ∈ PWActive (d t).holder then 1 else 0

end ProtectiveWithdrawal.Cards
