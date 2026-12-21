module

public import ProtectiveWithdrawal.Cards.Definitions.D_offers_v1
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Joint masses of a departmental list and a common date from zero through H. -/
abbrev PWLaw (k H : ℕ) := Finset (PWReader k) → Fin (H + 1) → ℝ

/-- A report determines all joint masses, allowing dependence between list and date. -/
abbrev PWMechanism (k H : ℕ) := Finset (PWReader k) → PWLaw k H

/-- A feasible report requires a lottery on allowed lists. The zero law represents
no agreement on an infeasible report. Legality of the report is checked separately. -/
def PWLawOK {k H : ℕ} (a : ℕ) (minimal : Bool) (A : Finset (PWReader k))
    (p : PWLaw k H) : Prop :=
  (PWOfferSuccess a A →
    (∀ S t, 0 ≤ p S t) ∧ (∑ S, ∑ t, p S t) = 1 ∧
    ∀ S t, 0 < p S t → S ∈ PWLists a minimal A) ∧
  (¬ PWOfferSuccess a A → ∀ S t, p S t = 0)

/-- Unnormalized discounted mass of the announcement of S, summed over dates. -/
noncomputable def PWDiscounted {k H : ℕ} (δ : ℝ) (p : PWLaw k H)
    (S : Finset (PWReader k)) : ℝ :=
  ∑ t : Fin (H + 1), p S t * δ ^ t.val

/-- Expected payoff when both the common value and the registration cost are
discounted from the common start date to date zero. -/
noncomputable def PWUtility {k H : ℕ} (a r : ℕ) (δ : ℝ) (p : PWLaw k H)
    (j : Fin a) : ℝ :=
  ∑ S, PWDiscounted δ p S * (4 * (r : ℝ) - (PWCharge a S j : ℝ))

/-- For every legal profile, no legal omission by a single department raises
that department's expected payoff. -/
def PWTruthful {k H : ℕ} (a r : ℕ) (mode : PWOfferMode) (δ : ℝ)
    (μ : PWMechanism k H) : Prop :=
  ∀ (A B : Finset (PWReader k)) (j : Fin a),
    PWReport a mode A → PWReport a mode B → PWHides a A B j →
    PWUtility a r δ (μ B) j ≤ PWUtility a r δ (μ A) j

/-- Both the outcome rules and truthfulness are imposed only on legal reports. -/
def PWMechanismOK {k H : ℕ} (a r : ℕ) (mode : PWOfferMode) (minimal : Bool)
    (δ : ℝ) (μ : PWMechanism k H) : Prop :=
  (∀ A, PWReport a mode A → PWLawOK a minimal A (μ A)) ∧ PWTruthful a r mode δ μ

/-- Existence of one truthful mechanism with a common deadline H on every draw. -/
def PWDelayOK (k a r : ℕ) (mode : PWOfferMode) (minimal : Bool) (δ : ℝ) (H : ℕ) : Prop :=
  ∃ μ : PWMechanism k H, PWMechanismOK a r mode minimal δ μ

/-- Infimum of deadlines on the cycle specified by a and r. Attainment requires
a separate existence proof. -/
noncomputable def PWDelay (a r : ℕ) (mode : PWOfferMode) (minimal : Bool) (δ : ℝ) : ℕ :=
  sInf {H : ℕ | PWDelayOK (PWSize a r) a r mode minimal δ H}

end ProtectiveWithdrawal.Cards
