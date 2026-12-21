module

public import ProtectiveWithdrawal.Cards.Definitions.D_mechanism_v1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Probability that the announced list omits e, summed over all dates. -/
noncomputable def PWAbsent {k H : ℕ} (p : PWLaw k H) (e : PWReader k) : ℝ :=
  ∑ S, ∑ t, if e ∉ S then p S t else 0

/-- Compare every public event after conditioning on the absence of one
offered name with the same event after deleting just that name from the
report. Multiply both sides by the positive conditioning probability. -/
def PWErases {k H : ℕ} (a : ℕ) (mode : PWOfferMode) (η : ℝ)
    (μ : PWMechanism k H) : Prop :=
  ∀ A, PWReport a mode A → PWOfferSuccess a A → ∀ e ∈ A,
    let u := PWAbsent (μ A) e
    0 < u → ∀ E : Finset (PWReader k) → Fin (H + 1) → Bool,
      |(∑ S, ∑ t, if e ∉ S ∧ E S t then μ A S t else 0) -
        u * (∑ S, ∑ t, if E S t then μ (A.erase e) S t else 0)| ≤ u * η

/-- One mechanism must satisfy the deadline, truthfulness, inclusion
minimality and the bound on the total variation of the joint laws. -/
def PWTraceOK (k a r : ℕ) (mode : PWOfferMode) (δ η : ℝ) (H : ℕ) : Prop :=
  ∃ μ : PWMechanism k H, PWMechanismOK a r mode true δ μ ∧ PWErases a mode η μ

/-- Infimum of admissible deadlines. Attainment is a separate assertion. -/
noncomputable def PWTrace (a r : ℕ) (mode : PWOfferMode) (δ η : ℝ) : ℕ :=
  sInf {H : ℕ | PWTraceOK (PWSize a r) a r mode δ η H}

/-- The truncated logarithmic term for a tolerance in the unit interval,
with its value at exact agreement specified separately. -/
noncomputable def PWTraceCutoff (a : ℕ) (η : ℝ) : ℝ :=
  if η = 0 then (a : ℝ) else min (a : ℝ) (Real.log (1 / η))

end ProtectiveWithdrawal.Cards
