module

public import ProtectiveWithdrawal.Cards.Definitions.D_mechanism_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix C.2 and Section 5.1. In either two-department model a
three-quarter floor on expected discounts forces each department's
payoff at full reporting and after its own complete withdrawal to be
three quarters of value. The same holds at terminal discount three
quarters. For whole offers the fair coin at date zero and the sole
supplier at the deadline give an explicit truthful joint law, including
the case of fifteen readers (k = 7, r = 3). -/
def T_indifference : Prop :=
  ∀ (k r : ℕ) (δ : ℝ) (H : ℕ),
    1 ≤ k → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * 2 + 1) →
    0 < δ → δ < 1 →
    let v := 4 * (r : ℝ)
    let F := PWNames k 2
    let B := fun j : Fin 2 => F \ PWDept k 2 j.val
    (∀ (mode : PWOfferMode) (m : Bool) (μ : PWMechanism k H),
      (mode = PWOfferMode.whole ∨ mode = PWOfferMode.individual) →
      PWMechanismOK 2 r mode m δ μ →
      PWUtility 2 r δ (μ F) 0 + PWUtility 2 r δ (μ F) 1 ≤ 3 * v / 2 ∧
      (∀ j : Fin 2, δ ^ H * v ≤ PWUtility 2 r δ (μ (B j)) j ∧
        PWUtility 2 r δ (μ (B j)) j ≤ PWUtility 2 r δ (μ F) j) ∧
      ((δ ^ H = 3 / 4 ∨ ∀ A, PWReport 2 mode A → PWOfferSuccess 2 A →
          3 / 4 ≤ ∑ S, PWDiscounted δ (μ A) S) →
        ∀ j : Fin 2, PWUtility 2 r δ (μ (B j)) j = 3 * v / 4 ∧
          PWUtility 2 r δ (μ F) j = 3 * v / 4)) ∧
    (δ ^ H ≤ 3 / 4 → ∃ μ : PWMechanism k H,
      PWMechanismOK 2 r PWOfferMode.whole false δ μ ∧
      (∀ S t, μ F S t = if t = 0 then
        (if S = PWDept k 2 0 then 1 / 2 else 0) +
        (if S = PWDept k 2 1 then 1 / 2 else 0) else 0) ∧
      (∀ S t, μ ∅ S t = 0) ∧
      ∀ j : Fin 2,
        (PWDept k 2 j.val).card = 2 * r ∧
        (∀ S t, μ (PWDept k 2 j.val) S t =
          if t = Fin.last H then (if S = PWDept k 2 j.val then 1 else 0) else 0) ∧
        PWUtility 2 r δ (μ F) j = 3 * v / 4 ∧
        PWUtility 2 r δ (μ (B j)) j = δ ^ H * v ∧
        0 < PWUtility 2 r δ (μ (PWDept k 2 j.val)) j)

end ProtectiveWithdrawal.Cards
