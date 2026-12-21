module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix B.3. For three readers, choose the first and handover workers
and a personal source date causally. A personal check goes to its first
reader on a later low day. Eleven shifts per eighteen dates suffice to
serve all personal checks within eighteen days of creation. -/
def T_three_personal : Prop :=
  ∀ q : ℕ → ℕ, (∀ t, q t ≤ 2 ∧ q t + q (t + 1) ≤ 3) →
    ∃ p : (ℕ → PWReader 1) → ℕ → PWReader 1 × PWReader 1 × Option ℕ,
      (∀ (a b : ℕ → PWReader 1) (t : ℕ),
        (∀ s ≤ t, a s = b s) → p a t = p b t) ∧
      ∀ e : ℕ → PWReader 1,
        let F := fun t => (p e t).1
        let H := fun t => (p e t).2.1
        let P := fun t => (p e t).2.2
        (∀ t, F t ∈ PWActive (e t) ∧ H t ∈ PWActive (e t) ∧ F t ≠ H t) ∧
        (∀ t d, P t = some d → d < t ∧ q d = 2 ∧ q t < 2 ∧ F d = F t) ∧
        ((∀ (i : PWReader 1) (s : ℕ),
          11 ≤ ∑ t ∈ Finset.Ico s (s + 18), if i ∈ PWActive (e t) then 1 else 0) →
          ∀ d, q d = 2 → ∃ t, d < t ∧ t ≤ d + 18 ∧ P t = some d)

end ProtectiveWithdrawal.Cards
