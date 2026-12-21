module

public import ProtectiveWithdrawal.Cards.Definitions.D_eligibility_v1
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Workers when e holds the allowance. -/
def PWActive {k : ℕ} (e : PWReader k) : Finset (PWReader k) :=
  Finset.univ.filter fun i => PWDist e i % 2 ≠ 1

/-- First readings due on date t, starting on date zero, for a nonnegative rate. -/
noncomputable def PWDemand (rate : ℝ) (t : ℕ) : ℕ :=
  ⌊((t + 1 : ℕ) : ℝ) * rate⌋₊ - ⌊(t : ℝ) * rate⌋₊

/-- A holder and four counts per original reader. In a reservation plan the
last three counts specify available service. In an exact schedule they count
completed checks. -/
abbrev PWDay (k : ℕ) :=
  PWReader k × (PWReader k → ℕ) × (PWReader k → ℕ) × (PWReader k → ℕ) × (PWReader k → ℕ)

/-- Today's allowance holder. -/
def PWDay.holder {k : ℕ} (d : PWDay k) : PWReader k := d.1

/-- Today's first readings. -/
def PWDay.first {k : ℕ} (d : PWDay k) : PWReader k → ℕ := d.2.1

/-- Ordinary checks performed by the original reader. -/
def PWDay.own {k : ℕ} (d : PWDay k) : PWReader k → ℕ := d.2.2.1

/-- Ordinary checks handed over to other workers. -/
def PWDay.give {k : ℕ} (d : PWDay k) : PWReader k → ℕ := d.2.2.2.1

/-- Returned checks handed over to other workers. -/
def PWDay.back {k : ℕ} (d : PWDay k) : PWReader k → ℕ := d.2.2.2.2

/-- Route all handovers jointly. Each unit in row i and column j uses c
slots of j alone. The two handover classes have the same cost and eligible
workers, so each row may be split in a fixed order. The matrix can be
selected from today's counts alone. Unused slots are idle. -/
def PWDayOK {k : ℕ} (c q : ℕ) (d : PWDay k) : Prop :=
  (∑ i, d.first i) = q ∧
  ∃ h : PWReader k → PWReader k → ℕ,
    (∀ i, h i i = 0) ∧
    (∀ i, (∑ j, h i j) = d.give i + d.back i) ∧
    (∀ j, d.first j + d.own j + c * (∑ i, h i j) ≤
      if j ∈ PWActive d.holder then 2 else 0)

/-- Total strictly before date b. -/
def PWSum (f : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ t ∈ Finset.range b, f t

/-- One queue in arrival order. Service through t can use only checks
created before t. All checks created before b are done before b+D. -/
def PWExact (D : ℕ) (arrivals service : ℕ → ℕ) : Prop :=
  (∀ t, PWSum service (t + 1) ≤ PWSum arrivals t) ∧
  (∀ b, PWSum arrivals b ≤ PWSum service (b + D))

/-- Reservation test for one queue. Arrivals in [a,b) have their service
windows inside [a+1,b+D). Unused reservations are allowed. -/
def PWCover (D : ℕ) (arrivals service : ℕ → ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ b →
    (∑ t ∈ Finset.Ico a b, arrivals t) ≤ ∑ t ∈ Finset.Ico (a + 1) (b + D), service t

/-- A complete policy maps break requests and refusals to daily decisions. -/
abbrev PWTaskPolicy (k : ℕ) := PWStream k → PWStream k → ℕ → PWDay k

/-- The break request for today is visible. Today's refusal follows the decision. -/
def PWTaskCausal {k : ℕ} (p : PWTaskPolicy k) : Prop :=
  ∀ (a b r s : PWStream k) (t : ℕ), (∀ u ≤ t, a u = b u) → (∀ u < t, r u = s u) →
    p a r t = p b s t

/-- No refusals, or refusals by any readers subject to one group spacing L. -/
def PWRefusals {k : ℕ} (mode : Option ℕ) (r : PWStream k) : Prop :=
  match mode with
  | none => ∀ t, r t = none
  | some L => PWLegal L Finset.univ r

/-- A refusal must return one of the checks generated today by that reader. -/
def PWOffered {k : ℕ} (r : PWStream k) (d : ℕ → PWDay k) : Prop :=
  ∀ t i, r t = some i → 0 < (d t).first i

/-- Number of checks returned by i at the end of t. -/
def PWReturned {k : ℕ} (r : PWStream k) (i : PWReader k) (t : ℕ) : ℕ :=
  if r t = some i then 1 else 0

/-- Test two queues per original reader. Only ordinary checks may be done
by that reader. Both classes may be handed to other workers. -/
def PWQueues {k : ℕ} (P : (ℕ → ℕ) → (ℕ → ℕ) → Prop)
    (r : PWStream k) (d : ℕ → PWDay k) : Prop :=
  ∀ i, P (PWReturned r i) (fun t => (d t).back i) ∧
    P (fun t => (d t).first i - PWReturned r i t)
      (fun t => (d t).own i + (d t).give i)

/-- On this play honor requests, bound the reflected loads, fit all tasks
in the workers' shifts and satisfy the chosen service test. -/
def PWPath {k : ℕ} (c : ℕ) (A : PWReader k → Finset (PWReader k)) (B rate : ℝ)
    (P : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (a r : PWStream k) (d : ℕ → PWDay k) : Prop :=
  (∀ t i, a t = some i → (d t).holder ∈ A i) ∧
  (∃ X, PWBoundedLoads (fun t => (d t).holder) X B) ∧
  (∀ t, PWDayOK c (PWDemand rate t) (d t)) ∧
  PWQueues P r d

/-- One causal policy must work on every legal play, including adaptive
refusals. Break spacing g is independent of the refusal mode. -/
def PWSchedule {k : ℕ} (c g : ℕ) (mode : Option ℕ)
    (A : PWReader k → Finset (PWReader k)) (B rate : ℝ)
    (P : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (p : PWTaskPolicy k) : Prop :=
  PWTaskCausal p ∧
  ∀ a r, PWLegal g Finset.univ a → PWRefusals mode r → PWOffered r (p a r) →
    PWPath c A B rate P a r (p a r)

end ProtectiveWithdrawal.Cards
