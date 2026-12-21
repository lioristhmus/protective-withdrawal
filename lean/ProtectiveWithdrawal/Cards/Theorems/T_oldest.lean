module

public import ProtectiveWithdrawal.Cards.Definitions.D_waiting_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix B.3, for either queue. Identify the selected task and track
queue size. While a date waits, it has seen strictly fewer eligible days
than the queue size just after entry. Enough eligible days thus guarantee
timely service. Timely service implies interval coverage for any weights. -/
def T_oldest : Prop :=
  (∀ (q : Finset ℕ) (E : ℕ → Bool),
    (PWFront q E = none ↔ ∀ d ∈ q, E d = false) ∧
    (∀ d, PWFront q E = some d →
      d ∈ q ∧ E d = true ∧ ∀ e ∈ q, E e = true → d ≤ e)) ∧
  (∀ (enter : ℕ → Bool) (eligible : ℕ → ℕ → Bool)
      (Q : ℕ → Finset ℕ) (svc : ℕ → Option ℕ),
    PWWaiting enter eligible Q svc →
    (∀ t, Q t ⊆ Finset.range t) ∧
    (∀ t, (Q (t + 1)).card + (if svc t = none then 0 else 1) =
      (Q t).card + (if enter t then 1 else 0)) ∧
    (∀ t, ∀ d ∈ Q t, enter d = true ∧
      (∑ s ∈ Finset.Ico (d + 1) t, if eligible s d then 1 else 0) + 1 ≤
        (Q (d + 1)).card) ∧
    (∀ D : ℕ, (∀ d, enter d = true → (Q (d + 1)).card ≤
      ∑ s ∈ Finset.Ico (d + 1) (d + 1 + D), if eligible s d then 1 else 0) →
      ∀ d, enter d = true → ∃ s, d < s ∧ s ≤ d + D ∧ svc s = some d)) ∧
  (∀ (D : ℕ) (enter : ℕ → Bool) (svc : ℕ → Option ℕ),
    (∀ d, enter d = true → ∃ s, d < s ∧ s ≤ d + D ∧ svc s = some d) →
    ∀ f : ℕ → ℕ, PWCover D (fun d => if enter d then f d else 0)
      (fun t => ((svc t).map f).getD 0))

end ProtectiveWithdrawal.Cards
