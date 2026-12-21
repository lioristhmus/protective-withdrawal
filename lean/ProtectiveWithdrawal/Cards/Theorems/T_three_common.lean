module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix B.3. One causal selection rule handles the common queue.
For distinct working first readers and handover workers with the stated
shift bound, selections go to another reader on a later date and every
source date receives service within the next 21 days. -/
def T_three_common : Prop :=
  ∃ p : (ℕ → PWReader 1) → (ℕ → PWReader 1) → ℕ → Option ℕ,
    (∀ (F G H K : ℕ → PWReader 1) (t : ℕ),
      (∀ s ≤ t, F s = G s) → (∀ s ≤ t, H s = K s) → p F H t = p G K t) ∧
    ∀ F H e : ℕ → PWReader 1,
      (∀ t, F t ∈ PWActive (e t) ∧ H t ∈ PWActive (e t) ∧ F t ≠ H t) →
      (∀ (i : PWReader 1) (s u : ℕ),
        3 * (∑ t ∈ Finset.Ico s (s + u), if i ∈ PWActive (e t) then 1 else 0) ≤
          2 * u + 5) →
      (∀ t d, p F H t = some d → d < t ∧ F d ≠ H t) ∧
      (∀ d, ∃ t, d < t ∧ t ≤ d + 21 ∧ p F H t = some d)

end ProtectiveWithdrawal.Cards
