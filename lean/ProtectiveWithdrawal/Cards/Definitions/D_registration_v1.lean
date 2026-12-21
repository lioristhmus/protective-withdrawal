module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- A profile assigns a list to each department. Legality is imposed separately. -/
abbrev PWRegistration (k a : ℕ) := Fin a → Finset (PWReader k)

/-- Each department may register any subset of its members. -/
def PWRegLegal {k a : ℕ} (S : PWRegistration k a) : Prop :=
  ∀ j, S j ⊆ PWDept k a j.val

/-- Pool available on request dates, before applying the requester's eligibility test. -/
def PWRegPool {k a : ℕ} (S : PWRegistration k a) : Finset (PWReader k) :=
  PWOutside k a ∪ Finset.univ.biUnion S

/-- The pool restores the minimum capacity for all readers. -/
def PWRegSuccess {k a : ℕ} (S : PWRegistration k a) : Prop :=
  PWMinimum (2 * a + 1) Finset.univ (PWAuth (PWRegPool S)) ↑(4 * k + 1 : ℕ)

open scoped Classical in
/-- The unit cost per name is paid regardless of success. -/
noncomputable def PWRegPayoff {k a : ℕ} (v : Fin a → ℝ) (S : PWRegistration k a)
    (j : Fin a) : ℝ :=
  v j * (if PWRegSuccess S then 1 else 0) - (S j).card

/-- No legal replacement of j's list raises its payoff, holding all other lists fixed. -/
def PWRegBestResponse {k a : ℕ} (v : Fin a → ℝ) (S : PWRegistration k a)
    (j : Fin a) : Prop :=
  ∀ A : Finset (PWReader k), A ⊆ PWDept k a j.val →
    PWRegPayoff v (Function.update S j A) j ≤ PWRegPayoff v S j

/-- Simultaneous pure equilibrium without advance commitments. -/
def PWRegPureNash {k a : ℕ} (v : Fin a → ℝ) (S : PWRegistration k a) : Prop :=
  PWRegLegal S ∧ ∀ j, PWRegBestResponse v S j

/-- Expected payoff under one public draw of the entire profile. -/
noncomputable def PWRegExpected {k a m : ℕ} (v : Fin a → ℝ) (p : Fin m → ℝ)
    (S : Fin m → PWRegistration k a) (j : Fin a) : ℝ :=
  ∑ i, p i * PWRegPayoff v (S i) j

/-- A successful agreement with signers J. Signers compare the expected payoff
to cancellation at zero. Every nonsigner can choose its list after seeing the draw. -/
def PWAgreement {k a m : ℕ} (v : Fin a → ℝ) (J : Finset (Fin a)) (p : Fin m → ℝ)
    (S : Fin m → PWRegistration k a) : Prop :=
  (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
  (∀ i, PWRegLegal (S i) ∧ PWRegSuccess (S i)) ∧
  (∀ j ∈ J, 0 ≤ PWRegExpected v p S j) ∧
  (∀ i, ∀ j ∉ J, PWRegBestResponse v (S i) j)

/-- Existence of some finite public lottery satisfying the agreement conditions. -/
def PWHasAgreement (k : ℕ) {a : ℕ} (v : Fin a → ℝ) (J : Finset (Fin a)) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (S : Fin m → PWRegistration k a), PWAgreement v J p S

/-- Expected payoff from fixing j's action to A against independent random choices.
The original index of j is summed out after replacing its action. -/
noncomputable def PWRegFixedPayoff {k a : ℕ} (v : Fin a → ℝ) {m : Fin a → ℕ}
    (w : ∀ j, Fin (m j) → ℝ) (x : ∀ j, Fin (m j) → Finset (PWReader k))
    (j : Fin a) (A : Finset (PWReader k)) : ℝ :=
  ∑ ω : (∀ l, Fin (m l)), (∏ l, w l (ω l)) *
    PWRegPayoff v (Function.update (fun l => x l (ω l)) j A) j

/-- Simultaneous mixed equilibrium. Each distribution lists only positive weights,
possibly repeating actions. Each action in its support must be a best response. -/
def PWRegMixedNash {k a : ℕ} (v : Fin a → ℝ) {m : Fin a → ℕ}
    (w : ∀ j, Fin (m j) → ℝ) (x : ∀ j, Fin (m j) → Finset (PWReader k)) : Prop :=
  (∀ j i, 0 < w j i) ∧ (∀ j, (∑ i, w j i) = 1) ∧
  (∀ j i, x j i ⊆ PWDept k a j.val) ∧
  (∀ j i, ∀ A : Finset (PWReader k), A ⊆ PWDept k a j.val →
    PWRegFixedPayoff v w x j A ≤ PWRegFixedPayoff v w x j (x j i))

end ProtectiveWithdrawal.Cards
