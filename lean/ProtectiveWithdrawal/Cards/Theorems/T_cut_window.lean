module

public import ProtectiveWithdrawal.Cards.Definitions.D_offers_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_plan_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix C.3. After adjoining the fixed readers, all windows succeed
exactly when each cut has an ordered even-odd pair in its suffix or its
prefix, or an odd suffix offer and an even prefix offer. -/
def T_cut_window : Prop :=
  ∀ (k a r : ℕ), 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    ∀ A : Finset (PWReader k),
      let E := fun t : Fin r => fun j : Fin a => PWSlot k a t.val j.val 0 ∈ A
      let O := fun t : Fin r => fun j : Fin a => PWSlot k a t.val j.val 1 ∈ A
      PWOfferSuccess a A ↔ ∀ (t : Fin r) (u : ℕ), u < 2 * a + 1 →
        (∃ e o : Fin a, E t e ∧ O t o ∧ u ≤ 2 * e.val ∧ e ≤ o) ∨
        (∃ e o : Fin a, E (PWNext t) e ∧ O (PWNext t) o ∧ e ≤ o ∧ 2 * o.val + 1 < u) ∨
        ((∃ o, O t o ∧ u ≤ 2 * o.val + 1) ∧ (∃ e, E (PWNext t) e ∧ 2 * e.val < u))

end ProtectiveWithdrawal.Cards
