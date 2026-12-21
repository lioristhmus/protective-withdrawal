module

public import ProtectiveWithdrawal.Cards.Definitions.D_erasure_v1
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix D, positive tolerance. Count all inclusion-minimal successes
on the full roster of departmental names. The logarithmic ceiling is the
least deadline satisfying this construction's discount inequality. Each
deadline satisfying it admits the individual-offer joint-law guarantee. -/
def T_exact_names : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    let M := (PWLists a true (PWNames k a)).card
    2 ≤ M ∧ M ≤ (∑ j ∈ Finset.Icc 1 (PWWidth r), Nat.choose (2 * r * a) j) ∧
    ∀ δ η : ℝ, 0 < δ → δ < 1 → 0 < η → η ≤ 1 →
      (∀ H : ℕ, δ ^ H ≤ η / (M : ℝ) → PWTraceOK k a r PWOfferMode.individual δ η H) ∧
      IsLeast {H : ℕ | δ ^ H ≤ η / (M : ℝ)}
        ⌈Real.log ((M : ℝ) / η) / Real.log (1 / δ)⌉₊

end ProtectiveWithdrawal.Cards
