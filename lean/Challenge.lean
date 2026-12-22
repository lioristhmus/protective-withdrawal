module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ExistsUnique
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# When Protection Requires Withdrawal
Lior Isthmus, v1.1. Read the model definitions below before the numbered groups.
The holes mark statements for comparison. All proofs live in the separate solution.
-/
@[expose] public section
namespace ProtectiveWithdrawal.Cards

/-- Clockwise labels on the odd cycle. -/
abbrev PWReader (k : ℕ) := Fin (2 * k + 1)
/-- Each round has either no request or a request from one reader. -/
abbrev PWStream (k : ℕ) := ℕ → Option (PWReader k)
/-- The output is the allowance holder in each round. -/
abbrev PWPolicy (k : ℕ) := PWStream k → ℕ → PWReader k
/-- Clockwise distance from the allowance holder to a reader. -/
def PWDist {k : ℕ} (e i : PWReader k) : ℕ :=
  if e.val ≤ i.val then i.val - e.val else i.val + (2 * k + 1) - e.val
/-- Each authorized holder gives the requester a break. -/
def PWAllowable {k : ℕ} (A : PWReader k → Finset (PWReader k)) : Prop := ∀ i, ∀ e ∈ A i, PWDist e i % 2 = 1
/-- Requests come from R. Successive request dates differ by at least g. -/
def PWLegal {k : ℕ} (g : ℕ) (R : Finset (PWReader k)) (a : PWStream k) : Prop :=
  (∀ t i, a t = some i → i ∈ R) ∧ (∀ s t, s < t → a s ≠ none → a t ≠ none → s + g ≤ t)
/-- Today's choice can use today's request and the entire past. -/
def PWCausal {k : ℕ} (policy : PWPolicy k) : Prop :=
  ∀ (a b : PWStream k) (t : ℕ), (∀ s ≤ t, a s = b s) → policy a t = policy b t
/-- Loads start at zero. Natural subtraction discards unused recovery. -/
def PWBoundedLoads {k : ℕ} (e : ℕ → PWReader k) (X : ℕ → PWReader k → ℕ) (B : ℝ) : Prop :=
  (∀ i, X 0 i = 0) ∧ (∀ t i, X (t + 1) i = X t i + k -
    (if PWDist (e t) i % 2 = 1 then 2 * k + 1 else 0)) ∧ (∀ t i, (X t i : ℝ) ≤ B)
/-- A single causal policy grants all requests and bounds loads by B on every legal stream. -/
def PWFeasible {k : ℕ} (g : ℕ) (R : Finset (PWReader k))
    (A : PWReader k → Finset (PWReader k)) (B : ℝ) : Prop :=
  ∃ policy : PWPolicy k, PWCausal policy ∧ ∀ a, PWLegal g R a →
      (∀ t i, a t = some i → policy a t ∈ A i) ∧ ∃ X, PWBoundedLoads (policy a) X B
/-- B is attained and is least among feasible real capacities. -/
def PWMinimum {k : ℕ} (g : ℕ) (R : Finset (PWReader k))
    (A : PWReader k → Finset (PWReader k)) (B : ℝ) : Prop :=
  PWFeasible g R A B ∧ ∀ C : ℝ, PWFeasible g R A C → B ≤ C
/-- Every requester has an authorized name in every g consecutive positions, with wraparound. -/
def PWWindow {k : ℕ} (g : ℕ) (A : PWReader k → Finset (PWReader k)) : Prop :=
  ∀ (i : PWReader k) (t : ℕ), ∃ d : ℕ, d < g ∧
    (⟨(t + d) % (2 * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : PWReader k) ∈ A i

/-- The reader at clockwise position t, reducing modulo the cycle length. -/
def PWAt (k t : ℕ) : PWReader k := ⟨t % (2 * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
/-- Members of the available pool who give reader i a break. -/
def PWAuth {k : ℕ} (S : Finset (PWReader k)) (i : PWReader k) : Finset (PWReader k) :=
  S.filter fun e => PWDist e i % 2 = 1
/-- All positive successive gaps are odd. A singleton has gap one turn. -/
def PWOddGaps {k : ℕ} (S : Finset (PWReader k)) : Prop := ∀ t d : ℕ, 0 < d → d ≤ 2 * k + 1 →
    PWAt k t ∈ S → PWAt k (t + d) ∈ S → (∀ j : ℕ, 0 < j → j < d → PWAt k (t + j) ∉ S) → d % 2 = 1
/-- Readers at the last position of each block of length 2a+1. -/
def PWOutside (k a : ℕ) : Finset (PWReader k) :=
  Finset.univ.filter fun e : PWReader k => e.val % (2 * a + 1) = 2 * a
/-- The two residue classes assigned to department j for j < a. -/
def PWDept (k a j : ℕ) : Finset (PWReader k) := Finset.univ.filter fun e : PWReader k =>
    e.val % (2 * a + 1) = 2 * j ∨ e.val % (2 * a + 1) = 2 * j + 1
/-- A pool with both offsets 2j and 2h+1 and all outside names. -/
def PWPair (k a j h : ℕ) : Finset (PWReader k) := Finset.univ.filter fun e : PWReader k =>
    e.val % (2 * a + 1) = 2 * a ∨ e.val % (2 * a + 1) = 2 * j ∨ e.val % (2 * a + 1) = 2 * h + 1
/-- Each requester has an authorized name in every window of length g. -/
def PWPoolWindow {k : ℕ} (g : ℕ) (S : Finset (PWReader k)) : Prop := PWWindow g (PWAuth S)
/-- Each requester has at least r authorized names in S. -/
def PWPoolCount {k : ℕ} (r : ℕ) (S : Finset (PWReader k)) : Prop := ∀ i, r ≤ (PWAuth S i).card
/-- Distinct members of S in the g consecutive positions starting at t. -/
def PWWinSet {k : ℕ} (S : Finset (PWReader k)) (g t : ℕ) : Finset (PWReader k) :=
  S ∩ ((Finset.range g).image fun d => PWAt k (t + d))

/-- Capacity B with real recovery R, both rules and requests at least five rounds apart. -/
def PWRecFeasible (R B : ℝ) : Prop := ∃ policy : PWPolicy 7, PWCausal policy ∧
    ∀ a, PWLegal 5 Finset.univ a → (∀ t i, a t = some i → policy a t ∈ PWAuth (PWOutside 7 2) i) ∧
      ∃ X : ℕ → PWReader 7 → ℝ, (∀ i, X 0 i = 0) ∧ (∀ t i, X (t + 1) i =
          if PWDist (policy a t) i % 2 = 1 then max 0 (X t i - R) else X t i + 7) ∧
        (∀ t i, X t i ≤ B)
/-- Loads in units of 3.5 at recovery 10.5. -/
abbrev PWRecState := PWReader 7 → ℕ
/-- A break removes up to three units and work adds two. -/
def PWRecStep (x : PWRecState) (e : PWReader 7) : PWRecState :=
  fun i => if PWDist e i % 2 = 1 then x i - 3 else x i + 2
/-- The initial loads and every subsequent prefix stay at most c. -/
def PWRecSafe (x : PWRecState) (w : List (PWReader 7)) (c : ℕ) : Prop :=
  match w with
  | [] => ∀ i, x i ≤ c
  | e :: u => (∀ i, x i ≤ c) ∧ PWRecSafe (PWRecStep x e) u c
/-- A family containing zero and closed under legal quiet and requested continuations. -/
def PWRecGame (W : PWRecState → Prop) : Prop := W 0 ∧ ∀ x, W x → (∀ i, x i ≤ 4) ∧
    (∃ e, W (PWRecStep x e)) ∧ (∀ f ∈ PWOutside 7 2, ∃ u : List (PWReader 7),
      u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧ W ((f :: u).foldl PWRecStep x))

/-- A profile assigns a list to each department. Legality is imposed separately. -/
abbrev PWRegistration (k a : ℕ) := Fin a → Finset (PWReader k)
/-- Each department may register any subset of its members. -/
def PWRegLegal {k a : ℕ} (S : PWRegistration k a) : Prop := ∀ j, S j ⊆ PWDept k a j.val
/-- Pool available on request dates, before applying the requester's eligibility test. -/
def PWRegPool {k a : ℕ} (S : PWRegistration k a) : Finset (PWReader k) :=
  PWOutside k a ∪ Finset.univ.biUnion S
/-- The pool restores the minimum capacity for all readers. -/
def PWRegSuccess {k a : ℕ} (S : PWRegistration k a) : Prop :=
  PWMinimum (2 * a + 1) Finset.univ (PWAuth (PWRegPool S)) ↑(4 * k + 1 : ℕ)
open scoped Classical in
/-- The unit cost per name is paid regardless of success. -/
noncomputable def PWRegPayoff {k a : ℕ} (v : Fin a → ℝ) (S : PWRegistration k a) (j : Fin a) : ℝ :=
  v j * (if PWRegSuccess S then 1 else 0) - (S j).card
/-- No legal replacement of j's list raises its payoff, holding all other lists fixed. -/
def PWRegBestResponse {k a : ℕ} (v : Fin a → ℝ) (S : PWRegistration k a) (j : Fin a) : Prop :=
  ∀ A : Finset (PWReader k), A ⊆ PWDept k a j.val →
    PWRegPayoff v (Function.update S j A) j ≤ PWRegPayoff v S j
/-- Simultaneous pure equilibrium without advance commitments. -/
def PWRegPureNash {k a : ℕ} (v : Fin a → ℝ) (S : PWRegistration k a) : Prop :=
  PWRegLegal S ∧ ∀ j, PWRegBestResponse v S j
/-- Expected payoff under one public draw of the entire profile. -/
noncomputable def PWRegExpected {k a m : ℕ} (v : Fin a → ℝ) (p : Fin m → ℝ)
    (S : Fin m → PWRegistration k a) (j : Fin a) : ℝ := ∑ i, p i * PWRegPayoff v (S i) j
/-- All draws succeed, signers have nonnegative expected payoffs and nonsigners best respond per draw. -/
def PWAgreement {k a m : ℕ} (v : Fin a → ℝ) (J : Finset (Fin a)) (p : Fin m → ℝ)
    (S : Fin m → PWRegistration k a) : Prop := (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
  (∀ i, PWRegLegal (S i) ∧ PWRegSuccess (S i)) ∧ (∀ j ∈ J, 0 ≤ PWRegExpected v p S j) ∧
  (∀ i, ∀ j ∉ J, PWRegBestResponse v (S i) j)
/-- Existence of some finite public lottery satisfying the agreement conditions. -/
def PWHasAgreement (k : ℕ) {a : ℕ} (v : Fin a → ℝ) (J : Finset (Fin a)) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (S : Fin m → PWRegistration k a), PWAgreement v J p S
/-- Expected payoff from a fixed list against independent opponents. -/
noncomputable def PWRegFixedPayoff {k a : ℕ} (v : Fin a → ℝ) {m : Fin a → ℕ}
    (w : ∀ j, Fin (m j) → ℝ) (x : ∀ j, Fin (m j) → Finset (PWReader k))
    (j : Fin a) (A : Finset (PWReader k)) : ℝ := ∑ ω : (∀ l, Fin (m l)), (∏ l, w l (ω l)) *
    PWRegPayoff v (Function.update (fun l => x l (ω l)) j A) j
/-- Independent mixing with positive weights and best responses throughout each support. -/
def PWRegMixedNash {k a : ℕ} (v : Fin a → ℝ) {m : Fin a → ℕ}
    (w : ∀ j, Fin (m j) → ℝ) (x : ∀ j, Fin (m j) → Finset (PWReader k)) : Prop :=
  (∀ j i, 0 < w j i) ∧ (∀ j, (∑ i, w j i) = 1) ∧ (∀ j i, x j i ⊆ PWDept k a j.val) ∧
  (∀ j i, ∀ A : Finset (PWReader k), A ⊆ PWDept k a j.val →
    PWRegFixedPayoff v w x j A ≤ PWRegFixedPayoff v w x j (x j i))

/-- Readers whose names require a departmental offer. -/
def PWNames (k a : ℕ) : Finset (PWReader k) := (PWOutside k a)ᶜ
/-- Number of registrations charged to department j. -/
def PWCharge {k : ℕ} (a : ℕ) (S : Finset (PWReader k)) (j : Fin a) : ℕ := (S ∩ PWDept k a j.val).card
/-- The window test after adjoining outside readers. List legality is separate. -/
def PWOfferSuccess {k : ℕ} (a : ℕ) (S : Finset (PWReader k)) : Prop :=
  PWPoolWindow (2 * a + 1) (PWOutside k a ∪ S)
/-- A successful list from which no single name can be removed. -/
def PWMinimalList {k : ℕ} (a : ℕ) (S : Finset (PWReader k)) : Prop :=
  PWOfferSuccess a S ∧ ∀ e ∈ S, ¬ PWOfferSuccess a (S.erase e)
/-- The three permitted forms of departmental reports. -/
abbrev PWOfferMode := Option Bool
/-- Departments offer all their members or none. -/
abbrev PWOfferMode.whole : PWOfferMode := none
/-- Departments may offer arbitrary subsets of their members. -/
abbrev PWOfferMode.individual : PWOfferMode := some false
/-- At most one member is available per department. -/
abbrev PWOfferMode.single : PWOfferMode := some true
/-- Legal reports in the specified model, excluding all outside readers. -/
def PWReport {k : ℕ} (a : ℕ) (mode : PWOfferMode) (A : Finset (PWReader k)) : Prop :=
  A ⊆ PWNames k a ∧
    match mode with
    | none => ∀ j : Fin a, A ∩ PWDept k a j.val = ∅ ∨ PWDept k a j.val ⊆ A
    | some false => True
    | some true => ∀ j : Fin a, PWCharge a A j ≤ 1
/-- Only department j may omit names. Both reports must be checked separately. -/
def PWHides {k : ℕ} (a : ℕ) (A B : Finset (PWReader k)) (j : Fin a) : Prop :=
  B ⊆ A ∧ A \ B ⊆ PWDept k a j.val
open scoped Classical in
/-- Successful subsets of A, restricted to inclusion-minimal lists when requested. -/
noncomputable def PWLists {k : ℕ} (a : ℕ) (minimal : Bool) (A : Finset (PWReader k)) :
    Finset (Finset (PWReader k)) :=
  A.powerset.filter fun S => if minimal then PWMinimalList a S else PWOfferSuccess a S
/-- Half the cycle length rounded down. For odd r this is the parameter k. -/
def PWSize (a r : ℕ) : ℕ := (r * (2 * a + 1)) / 2
/-- The expression K used for the size bound in Appendix C. -/
def PWWidth (r : ℕ) : ℕ := 4 * r - 2

/-- Joint masses of a departmental list and a common date from zero through H. -/
abbrev PWLaw (k H : ℕ) := Finset (PWReader k) → Fin (H + 1) → ℝ
/-- A report determines all joint masses, allowing dependence between list and date. -/
abbrev PWMechanism (k H : ℕ) := Finset (PWReader k) → PWLaw k H
/-- A lottery on allowed lists for a feasible report and the zero law for an infeasible one. -/
def PWLawOK {k H : ℕ} (a : ℕ) (minimal : Bool) (A : Finset (PWReader k)) (p : PWLaw k H) : Prop :=
  (PWOfferSuccess a A → (∀ S t, 0 ≤ p S t) ∧ (∑ S, ∑ t, p S t) = 1 ∧
    ∀ S t, 0 < p S t → S ∈ PWLists a minimal A) ∧ (¬ PWOfferSuccess a A → ∀ S t, p S t = 0)
/-- Unnormalized discounted mass of the announcement of S, summed over dates. -/
noncomputable def PWDiscounted {k H : ℕ} (δ : ℝ) (p : PWLaw k H) (S : Finset (PWReader k)) : ℝ :=
  ∑ t : Fin (H + 1), p S t * δ ^ t.val
/-- Expected discounted net payoff for a single department. -/
noncomputable def PWUtility {k H : ℕ} (a r : ℕ) (δ : ℝ) (p : PWLaw k H) (j : Fin a) : ℝ :=
  ∑ S, PWDiscounted δ p S * (4 * (r : ℝ) - (PWCharge a S j : ℝ))
/-- On legal reports no department gains by withholding names. -/
def PWTruthful {k H : ℕ} (a r : ℕ) (mode : PWOfferMode) (δ : ℝ) (μ : PWMechanism k H) : Prop :=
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
/-- Infimum of feasible deadlines at the prescribed cycle size. Attainment is a theorem. -/
noncomputable def PWDelay (a r : ℕ) (mode : PWOfferMode) (minimal : Bool) (δ : ℝ) : ℕ :=
  sInf {H : ℕ | PWDelayOK (PWSize a r) a r mode minimal δ H}

/-- Probability that the announced list omits e, summed over all dates. -/
noncomputable def PWAbsent {k H : ℕ} (p : PWLaw k H) (e : PWReader k) : ℝ :=
  ∑ S, ∑ t, if e ∉ S then p S t else 0
/-- After nonselection the joint list-date law differs from deletion by at most η in total variation. -/
def PWErases {k H : ℕ} (a : ℕ) (mode : PWOfferMode) (η : ℝ) (μ : PWMechanism k H) : Prop :=
  ∀ A, PWReport a mode A → PWOfferSuccess a A → ∀ e ∈ A,
    let u := PWAbsent (μ A) e
    0 < u → ∀ E : Finset (PWReader k) → Fin (H + 1) → Bool,
      |(∑ S, ∑ t, if e ∉ S ∧ E S t then μ A S t else 0) -
        u * (∑ S, ∑ t, if E S t then μ (A.erase e) S t else 0)| ≤ u * η
/-- A truthful minimal-list mechanism meeting deadline H and the conditional erasure bound. -/
def PWTraceOK (k a r : ℕ) (mode : PWOfferMode) (δ η : ℝ) (H : ℕ) : Prop :=
  ∃ μ : PWMechanism k H, PWMechanismOK a r mode true δ μ ∧ PWErases a mode η μ
/-- Infimum of admissible deadlines. Attainment is a separate assertion. -/
noncomputable def PWTrace (a r : ℕ) (mode : PWOfferMode) (δ η : ℝ) : ℕ :=
  sInf {H : ℕ | PWTraceOK (PWSize a r) a r mode δ η H}
/-- Truncation of log(1/η) at a, taking value a at zero tolerance. -/
noncomputable def PWTraceCutoff (a : ℕ) (η : ℝ) : ℝ :=
  if η = 0 then (a : ℝ) else min (a : ℝ) (Real.log (1 / η))

/-- Workers when e holds the allowance. -/
def PWActive {k : ℕ} (e : PWReader k) : Finset (PWReader k) :=
  Finset.univ.filter fun i => PWDist e i % 2 ≠ 1
/-- First readings due on date t, starting on date zero, for a nonnegative rate. -/
noncomputable def PWDemand (rate : ℝ) (t : ℕ) : ℕ := ⌊((t + 1 : ℕ) : ℝ) * rate⌋₊ - ⌊(t : ℝ) * rate⌋₊
/-- A holder and four counts per reader for first readings, own checks and two handover classes. -/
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
/-- Joint routing of handovers to other workers under the daily slot and activity conditions. -/
def PWDayOK {k : ℕ} (c q : ℕ) (d : PWDay k) : Prop := (∑ i, d.first i) = q ∧
  ∃ h : PWReader k → PWReader k → ℕ, (∀ i, h i i = 0) ∧ (∀ i, (∑ j, h i j) = d.give i + d.back i) ∧
    (∀ j, d.first j + d.own j + c * (∑ i, h i j) ≤ if j ∈ PWActive d.holder then 2 else 0)
/-- Total strictly before date b. -/
def PWSum (f : ℕ → ℕ) (b : ℕ) : ℕ := ∑ t ∈ Finset.range b, f t
/-- FIFO completion after arrival and within D days, expressed by cumulative counts. -/
def PWExact (D : ℕ) (arrivals service : ℕ → ℕ) : Prop :=
  (∀ t, PWSum service (t + 1) ≤ PWSum arrivals t) ∧ (∀ b, PWSum arrivals b ≤ PWSum service (b + D))
/-- Service reservations in the union of the windows of each consecutive arrival interval. -/
def PWCover (D : ℕ) (arrivals service : ℕ → ℕ) : Prop := ∀ a b : ℕ, a ≤ b →
    (∑ t ∈ Finset.Ico a b, arrivals t) ≤ ∑ t ∈ Finset.Ico (a + 1) (b + D), service t
/-- A complete policy maps break requests and refusals to daily decisions. -/
abbrev PWTaskPolicy (k : ℕ) := PWStream k → PWStream k → ℕ → PWDay k
/-- The break request for today is visible. Today's refusal follows the decision. -/
def PWTaskCausal {k : ℕ} (p : PWTaskPolicy k) : Prop :=
  ∀ (a b r s : PWStream k) (t : ℕ), (∀ u ≤ t, a u = b u) → (∀ u < t, r u = s u) → p a r t = p b s t
/-- No refusals, or refusals by any readers subject to one group spacing L. -/
def PWRefusals {k : ℕ} (mode : Option ℕ) (r : PWStream k) : Prop :=
  match mode with
  | none => ∀ t, r t = none
  | some L => PWLegal L Finset.univ r
/-- A refusal must return one of the checks generated today by that reader. -/
def PWOffered {k : ℕ} (r : PWStream k) (d : ℕ → PWDay k) : Prop := ∀ t i, r t = some i → 0 < (d t).first i
/-- Number of checks returned by i at the end of t. -/
def PWReturned {k : ℕ} (r : PWStream k) (i : PWReader k) (t : ℕ) : ℕ := if r t = some i then 1 else 0
/-- Two queues per reader. Only ordinary checks may be processed by the first reader. -/
def PWQueues {k : ℕ} (P : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (r : PWStream k) (d : ℕ → PWDay k) : Prop :=
  ∀ i, P (PWReturned r i) (fun t => (d t).back i) ∧ P (fun t => (d t).first i - PWReturned r i t)
      (fun t => (d t).own i + (d t).give i)
/-- The policy meets the request, load, slot and queue constraints on one play. -/
def PWPath {k : ℕ} (c : ℕ) (A : PWReader k → Finset (PWReader k)) (B rate : ℝ)
    (P : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (a r : PWStream k) (d : ℕ → PWDay k) : Prop :=
  (∀ t i, a t = some i → (d t).holder ∈ A i) ∧ (∃ X, PWBoundedLoads (fun t => (d t).holder) X B) ∧
  (∀ t, PWDayOK c (PWDemand rate t) (d t)) ∧ PWQueues P r d
/-- One causal policy meets all deadlines on all legal plays, including adaptive refusals. -/
def PWSchedule {k : ℕ} (c g : ℕ) (mode : Option ℕ)
    (A : PWReader k → Finset (PWReader k)) (B rate : ℝ)
    (P : (ℕ → ℕ) → (ℕ → ℕ) → Prop) (p : PWTaskPolicy k) : Prop := PWTaskCausal p ∧
  ∀ a r, PWLegal g Finset.univ a → PWRefusals mode r → PWOffered r (p a r) →
    PWPath c A B rate P a r (p a r)

/- §2–2.1 -/
/-- Equilibrium rosters, reflected loads and capacity without requests. -/
theorem paper_public_model : ∀ (k : ℕ), 1 ≤ k → ∀ (allowance : ℝ), 1 / 2 < allowance →
    let Reader := Fin (2 * k + 1)
    let pred (i : Reader) : Reader := ⟨if i.val = 0 then 2 * k else i.val - 1,
        iteInduction (c := i.val = 0) (motive := fun x : ℕ => x < 2 * k + 1)
          (fun _ => Nat.lt_succ_self (2 * k))
          (fun _ => Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt)⟩
    let dist (e i : Reader) := if e.val ≤ i.val then i.val - e.val else i.val + (2 * k + 1) - e.val
    let cost (holder : Option Reader) (i : Reader) (a : Reader → Bool) : ℝ := if a i = true then
        if holder = some i then 1 / 2 - allowance else 1 / 2
      else if a (pred i) = true then 0 else 1
    let optimal (holder : Option Reader) (s : Reader → Bool) :=
      ∀ i (t : Bool), cost holder i s ≤ cost holder i (Function.update s i t)
    (∀ (holder : Option Reader) (s : Reader → Bool),
      (optimal holder s ↔ ∃ e, holder = some e ∧ ∀ i, s i = false ↔ dist e i % 2 = 1) ∧
      (optimal holder s → ∀ i, (s i = true ∨ s (pred i) = true) ∧
        ((s i = true ∧ s (pred i) = true) ↔ holder = some i))) ∧
    (∀ s : Reader → Bool, (∀ i, s i = true ∨ s (pred i) = true) →
      let z : ℕ := ∑ i : Reader, if s i = false then 1 else 0
      let c : ℕ := ∑ i : Reader, if s i = true ∧ s (pred i) = true then 1 else 0
      2 * z + c = 2 * k + 1 ∧ (c ≤ 2 → z = k ∧ c = 1)) ∧
    (∀ (s : ℕ → Reader → Bool) (X : ℕ → Reader → ℕ), (∀ i, X 0 i = 0) →
      (∀ t i, X (t + 1) i = X t i + k - (if !s t i then 2 * k + 1 else 0)) → ∀ i : Reader,
        let breaks (a T : ℕ) := ∑ j ∈ Finset.range (T - a), if !s (a + j) i then 1 else 0
        ∀ T : ℕ, (∀ a ≤ T, k * (T - a) ≤ X T i + (2 * k + 1) * breaks a T) ∧
          ∃ a ≤ T, k * (T - a) = X T i + (2 * k + 1) * breaks a T) ∧ (∀ B : ℝ,
      (∃ (holder : ℕ → Option Reader) (s : ℕ → Reader → Bool) (X : ℕ → Reader → ℕ),
        (∀ t, optimal (holder t) (s t)) ∧ (∀ i, X 0 i = 0) ∧
        (∀ t i, X (t + 1) i = X t i + k - (if !s t i then 2 * k + 1 else 0)) ∧
        (∀ t i, (X t i : ℝ) ≤ B)) ↔ ((2 * k : ℕ) : ℝ) ≤ B) := by sorry

/-- An alternating equilibrium on every even cycle. -/
theorem paper_even : ∀ (k : ℕ), 1 ≤ k →
    let Reader := Fin (2 * k)
    let pred (i : Reader) : Reader := ⟨if i.val = 0 then 2 * k - 1 else i.val - 1,
        iteInduction (c := i.val = 0) (motive := fun x : ℕ => x < 2 * k)
          (fun _ => Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) (Nat.succ_pos 0))
          (fun _ => Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt)⟩
    let cost (i : Reader) (a : Reader → Bool) : ℝ :=
      if a i = true then 1 / 2 else if a (pred i) = true then 0 else 1
    ∃ s : Reader → Bool, (∀ i, s i = true ↔ s (pred i) = false) ∧
      ∀ i (t : Bool), cost i s ≤ cost i (Function.update s i t) := by sorry

/- Theorem 3.1 -/
/-- Eligibility and recurring relief. -/
theorem recurring_relief : ∀ (k g : ℕ) (A : PWReader k → Finset (PWReader k)),
    1 ≤ k → 3 ≤ g → PWAllowable A → (∀ R : Finset (PWReader k),
      ((∃ B : ℝ, PWFeasible g R A B) ↔ ∀ i ∈ R, 2 * k + 1 ≤ g * (A i).card) ∧
      ((∃ B : ℝ, PWFeasible g R A B) →
        ∃ B : ℝ, PWMinimum g R A B ∧ B ≤ ((4 * k * (k + 1) : ℕ) : ℝ))) ∧
    (∀ B : ℝ, PWMinimum g Finset.univ A B → ((4 * k + 1 : ℕ) : ℝ) ≤ B) ∧
    (PWMinimum g Finset.univ A ((4 * k + 1 : ℕ) : ℝ) ↔ PWWindow g A) := by sorry

/-- Cyclic gaps and windows. -/
theorem paper_gap_window : ∀ k : ℕ,
    let gap := fun (S : Finset (PWReader k)) (d : ℕ) =>
      0 < d ∧ d ≤ 2 * k + 1 ∧ ∃ t : ℕ, PWAt k t ∈ S ∧ PWAt k (t + d) ∈ S ∧
        ∀ j : ℕ, 0 < j → j < d → PWAt k (t + j) ∉ S
    let largest := fun S l => gap S l ∧ ∀ d, gap S d → d ≤ l
    (∀ (g : ℕ) (A : PWReader k → Finset (PWReader k)),
      PWWindow g A ↔ ∀ i, ∃ l, largest (A i) l ∧ l ≤ g) ∧ (¬ ∃ l, largest ∅ l) ∧
    (∀ (x : PWReader k) (l : ℕ), largest {x} l ↔ l = 2 * k + 1) ∧
    ∀ A : PWReader k → Finset (PWReader k), ¬ PWWindow 0 A := by sorry

/- §3.1 -/
/-- The fifteen-reader example. -/
theorem paper_fifteen :
  let U := PWDept 7 2 0
  let V := PWDept 7 2 1
  let O := PWOutside 7 2
  let all : Finset (PWReader 7) := Finset.univ
  let four := O ∪ {0, 1, 2, 3}
  let six := O ∪ {0, 5, 10} ∪ {3, 8, 13}
  let good := fun S : Finset (PWReader 7) => ∃ B : ℝ, PWFeasible 5 all (PWAuth S) B
  let sharp := fun S : Finset (PWReader 7) => PWMinimum 5 all (PWAuth S) 29
  let counts := fun (S : Finset (PWReader 7)) (a b : ℕ) =>
    (∀ i, (PWAuth S i).card = a ∨ (PWAuth S i).card = b) ∧
    (∃ i, (PWAuth S i).card = a) ∧ (∃ i, (PWAuth S i).card = b)
  (U = {0, 1, 5, 6, 10, 11} ∧ V = {2, 3, 7, 8, 12, 13} ∧ O = {4, 9, 14} ∧
    all \ U = O ∪ V ∧ all \ V = O ∪ U ∧ all \ (U ∪ V) = O) ∧
  ((∀ i, (PWAuth all i).card = 7) ∧ sharp all) ∧ (counts (O ∪ V) 4 5 ∧ sharp (O ∪ V)) ∧
  (counts (O ∪ U) 4 5 ∧ sharp (O ∪ U)) ∧ (counts O 1 2 ∧ ¬ good O ∧
    ∀ i, ¬ ∃ B : ℝ, PWFeasible 5 {i} (PWAuth O) B) ∧ (PWAuth all 1 = {0, 3, 5, 7, 9, 11, 13} ∧
    PWAuth (O ∪ V) 1 = {3, 7, 9, 13} ∧ PWAuth (O ∪ U) 1 = {0, 5, 9, 11} ∧
    PWAuth O 1 = {9} ∧ PWDist (9 : PWReader 7) 1 % 2 = 1 ∧ PWDist (9 : PWReader 7) 0 % 2 = 0) ∧
  (∃ p : PWPolicy 7, PWCausal p ∧ ∀ a : PWStream 7, (∀ s t, a s ≠ none → a t ≠ none → s = t) →
    (∀ S : Finset (PWReader 7), O ⊆ S → ∀ t i, a t = some i → p a t ∈ PWAuth S i) ∧
    ∃ X, PWBoundedLoads (p a) X 29) ∧ (∀ g : ℕ, 3 ≤ g →
    ((∃ B : ℝ, PWFeasible g all (PWAuth O) B) ↔ 15 ≤ g) ∧
    (15 ≤ g → PWMinimum g all (PWAuth O) 29)) ∧ ((∀ S, O ⊆ S → good S → 4 ≤ (S \ O).card) ∧
    (four \ O).card = 4 ∧ counts four 3 4 ∧ good four ∧ PWOddGaps four ∧
    Nat.card {S // O ⊆ S ∧ (S \ O).card = 4 ∧ good S} = 30 ∧
    ((1 + 3 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 3).coeff 2 = 30) ∧
  ((∀ S, O ⊆ S → sharp S → 6 ≤ (S \ O).card) ∧
    (six \ O).card = 6 ∧ six ∩ U = {0, 5, 10} ∧ six ∩ V = {3, 8, 13} ∧ sharp six ∧
    (∀ S, O ⊆ S → ((sharp S ∧ (S \ O).card = 6) ↔ S = O ∪ U ∨ S = O ∪ V ∨ S = six)) ∧
    Nat.card {S // O ⊆ S ∧ sharp S ∧ (S \ O).card = 6} = 3) := by sorry

/-- Replacing one volunteer. -/
theorem paper_exchange :
  let S : Finset (PWReader 7) := {0, 3, 4, 9, 10, 13, 14}
  let first := insert 11 (insert 8 S)
  let second := insert 5 (insert 8 S)
  let hits := fun (A : Finset (PWReader 7)) (g : ℕ) => ∀ t : ℕ, ∃ d : ℕ, d < g ∧ PWAt 7 (t + d) ∈ A
  PWOddGaps S ∧ (∃ B : ℝ, PWMinimum 5 Finset.univ (PWAuth S) B) ∧
  first ∩ PWDept 7 2 1 = {3, 8, 13} ∧ second ∩ PWDept 7 2 1 = {3, 8, 13} ∧
  PWAuth first 1 = {0, 3, 9, 11, 13} ∧ PWAuth second 1 = {0, 3, 5, 9, 13} ∧
  (∀ d : ℕ, d < 5 → PWAt 7 (4 + d) ∉ PWAuth first 1) ∧ (∀ g : ℕ, hits (PWAuth first 1) g ↔ 6 ≤ g) ∧
  (∀ g : ℕ, hits (PWAuth second 1) g ↔ 4 ≤ g) ∧
  (∀ i : PWReader 7, i ∉ second ↔ i.val % 5 = 1 ∨ i.val % 5 = 2) ∧ PWPoolWindow 5 second ∧
  (∃ B : ℝ, PWMinimum 5 Finset.univ (PWAuth first) B ∧ (↑(29 : ℕ) : ℝ) < B) ∧
  PWMinimum 5 Finset.univ (PWAuth second) ↑(29 : ℕ) := by sorry

/-- Under both exclusions the loads of readers 8 and 9 cannot both stay bounded. -/
theorem paper_both_rules :
  let U : List Nat := [0, 1, 5, 6, 10, 11]
  let V : List Nat := [2, 3, 7, 8, 12, 13]
  let Z := fun (e i : Fin 15) =>
    ([1, 3, 5, 7, 9, 11, 13] : List Nat).contains ((i.val + 15 - e.val) % 15)
  let eligible := fun e : Fin 15 => e.val ∉ U ∧ e.val ∉ V ∧ Z e 1 = true
  (∀ e : Fin 15, eligible e ↔ e = 9) ∧ ∀ (holder : Nat → Fin 15) (X : Nat → Fin 15 → Nat),
    (∀ j : Nat, eligible (holder (5 * j))) → (∀ i : Fin 15, X 0 i = 0) →
    (∀ (t : Nat) (i : Fin 15), X (t + 1) i = if Z (holder t) i then X t i - 8 else X t i + 7) →
    (∀ j : Nat, 10 * j ≤ X (5 * j) 8 + X (5 * j) 9) ∧
    (∀ B : Nat, ∃ t : Nat, B < X t 8 ∨ B < X t 9) := by sorry

/- §3.3 / A.3 -/
/-- Recovery and optimal capacity. -/
theorem paper_recovery : (∀ R : ℝ, 8 ≤ R → ((∃ B, PWRecFeasible R B) ↔ 21 / 2 ≤ R) ∧
    (21 / 2 ≤ R → ∃ B, IsLeast {C | PWRecFeasible R C} B ∧ B ≤ 49 / 2)) ∧
  IsLeast {C | PWRecFeasible (21 / 2) C} (49 / 2) := by sorry

/-- Empty twelfth iterate in the load model. -/
theorem paper_terminal :
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) => X x ∧ ∃ e, S (PWRecStep x e)
  let Φ := fun (S : PWRecState → Prop) (x : PWRecState) =>
    Q S x ∧ ∀ f ∈ PWOutside 7 2, ∃ u : List (PWReader 7),
      u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧ S ((f :: u).foldl PWRecStep x)
  let inc := fun (S T : PWRecState → Prop) => ∀ x, S x → T x
  let down := fun (S : PWRecState → Prop) => ∀ x y : PWRecState, S x → (∀ i, y i ≤ x i) → S y
  let A := fun n : ℕ => Q^[n] X
  let B := fun j : ℕ => Φ^[j] (A 5)
  (∀ x, X x → ∀ e, PWRecSafe x [e] 6) ∧ (∀ S T, inc S T → inc (Q S) (Q T) ∧ inc (Φ S) (Φ T)) ∧
  (∀ S, inc (Φ S) (Q S)) ∧ (∀ W, PWRecGame W → inc W X ∧
    (∀ S, inc W S → inc W (Φ S)) ∧ (∀ n, inc W (A n)) ∧ ∀ j, inc W (B j)) ∧
  (∀ n, inc (A (n+1)) (A n) ∧ down (A n)) ∧ (∀ j, inc (B (j+1)) (B j) ∧ down (B j)) ∧
  ∀ x, ¬ B 12 x := by sorry

/-- Counting the continuations from zero. -/
theorem paper_all_replies :
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) => X x ∧ ∃ e, S (PWRecStep x e)
  ∀ f : PWReader 7, Nat.card {u : List (PWReader 7) //
    u.length = 4 ∧ PWRecSafe 0 (f :: u) 6 ∧
      (Q^[5] X) ((f :: u).foldl PWRecStep 0)} = 252 := by sorry

/-- Stabilization of the quiet iterations. -/
theorem paper_quiet_fixed :
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) => X x ∧ ∃ e, S (PWRecStep x e)
  ∀ x, (Q^[5] X) x ↔ (Q^[6] X) x := by sorry

/-- Number of states in the quiet fixed point. -/
theorem paper_quiet_count :
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) => X x ∧ ∃ e, S (PWRecStep x e)
  Nat.card {x : PWRecState // (Q^[5] X) x} = 1918868854 := by sorry

/-- The penultimate state count. -/
theorem paper_stage_eleven :
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) => X x ∧ ∃ e, S (PWRecStep x e)
  let Φ := fun (S : PWRecState → Prop) (x : PWRecState) =>
    Q S x ∧ ∀ f ∈ PWOutside 7 2, ∃ u : List (PWReader 7),
      u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧ S ((f :: u).foldl PWRecStep x)
  Nat.card {x : PWRecState // (Φ^[11] (Q^[5] X)) x} = 128948 := by sorry

/-- The tenth iterate. -/
theorem paper_stage_ten :
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) => X x ∧ ∃ e, S (PWRecStep x e)
  let Φ := fun (S : PWRecState → Prop) (x : PWRecState) =>
    Q S x ∧ ∀ f ∈ PWOutside 7 2, ∃ u : List (PWReader 7),
      u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧ S ((f :: u).foldl PWRecStep x)
  Nat.card {x : PWRecState // (Φ^[10] (Q^[5] X)) x} = 30181884 := by sorry

/-- Winning states at a request date. -/
theorem paper_winning_states :
  let W := fun x : PWRecState => ∃ p : PWPolicy 7, PWCausal p ∧ ∀ a, PWLegal 5 Finset.univ a →
      (∀ t i, a t = some i → p a t ∈ PWAuth (PWOutside 7 2) i) ∧ ∃ L : ℕ → PWRecState, L 0 = x ∧
        (∀ t, L (t + 1) = PWRecStep (L t) (p a t)) ∧ ∀ t i, L t i ≤ 6
  let X := fun x : PWRecState => ∀ i, x i ≤ 4
  let Q := fun (S : PWRecState → Prop) (x : PWRecState) => X x ∧ ∃ e, S (PWRecStep x e)
  let Φ := fun (S : PWRecState → Prop) (x : PWRecState) =>
    Q S x ∧ ∀ f ∈ PWOutside 7 2, ∃ u : List (PWReader 7),
      u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧ S ((f :: u).foldl PWRecStep x)
  let inc := fun (S T : PWRecState → Prop) => ∀ x, S x → T x
  let A := fun n : ℕ => Q^[n] X
  let B := fun j : ℕ => Φ^[j] (A 5)
  inc W X ∧ (∀ S, inc W S → inc W (Φ S) ∧ inc (Φ S) (Q S)) ∧
    (∀ n, inc W (A n)) ∧ ∀ j, inc W (B j) := by sorry

/-- Holder frequency at real recovery. -/
theorem paper_real_frequency : ∀ (R B : ℝ) (e : ℕ → PWReader 7) (X : ℕ → PWReader 7 → ℝ) (T : ℕ),
    (∀ i, 0 ≤ X 0 i) → (∀ t < T, ∀ i, X (t + 1) i =
      if PWDist (e t) i % 2 = 1 then max 0 (X t i - R) else X t i + 7) →
    (∀ i, X T i ≤ B) →
    let b (i : PWReader 7) : ℕ := ∑ t ∈ Finset.range T, if PWDist (e t) i % 2 = 1 then 1 else 0
    let N : ℕ := ∑ t ∈ Finset.range T, if e t = 9 then 1 else 0
    (∀ i, 7 * (T : ℝ) ≤ (7 + R) * b i + B) ∧ N + b 8 + b 9 = T ∧ (7 + R) * N ≤ (R - 7) * T + 2 * B ∧
    ∀ s : ℕ, (∀ t < T, (s + t) % 5 = 0 → e t ∈ PWAuth (PWOutside 7 2) 1) →
      T + (s + 4) % 5 ≤ 5 * N + (s + T + 4) % 5 := by sorry

/-- Recovery envelope and worked trajectory. -/
theorem paper_recovery_example :
  let h : PWRecState := fun i => if i.val < 12 then (if i.val % 2 = 0 then 3 else 5)
    else if i.val = 12 then 2 else if i.val = 13 then 4 else 1
  let row (e : PWReader 7) : PWReader 7 × PWReader 7 × PWReader 7 × PWReader 7 := if e.val < 4 then
      if e.val % 2 = 0 then (e + 1, e + 2, e + 3, e + 4)
      else (0, e + 1, e + 2, e + 3)
    else if e.val % 2 = 0 then (0, 3, 2, 1) else (4, 3, 2, 1)
  (∀ c e i : PWReader 7,
    PWDist (PWAt 7 (c.val + e.val)) (PWAt 7 (c.val + i.val)) % 2 = PWDist e i % 2) ∧
  (∀ c e i : PWReader 7, PWDist (PWAt 7 (c.val + 16 - e.val)) (PWAt 7 (c.val + 15 - i.val)) % 2 =
      PWDist e i % 2) ∧ (∀ i, PWRecStep h 0 i ≤ h (PWAt 7 (i.val + 1))) ∧
  (h 1 = 5 ∧ PWRecStep h 0 1 = 2 ∧ PWRecStep h 0 1 < h 2 ∧ h 2 = 3) ∧ (∀ e i,
    let x₁ := PWRecStep h e
    let x₂ := PWRecStep x₁ (row e).1
    let x₃ := PWRecStep x₂ (row e).2.1
    let x₄ := PWRecStep x₃ (row e).2.2.1
    let x₅ := PWRecStep x₄ (row e).2.2.2
    h i ≤ 5 ∧ x₁ i ≤ 7 ∧ x₂ i ≤ 7 ∧ x₃ i ≤ 7 ∧ x₄ i ≤ 7 ∧ x₅ i ≤ 7 ∧
    x₅ i ≤ h (if e.val < 4 then PWAt 7 (25 - i.val) else i)) ∧
  (∀ e, e ∈ PWAuth (PWOutside 7 2) 1 ↔ e = 9) ∧ row 9 = (4, 3, 2, 1) ∧
  let pair (x : PWRecState) := (x 8, x 9)
  let y₁ := PWRecStep h 9
  let y₂ := PWRecStep y₁ 4
  let y₃ := PWRecStep y₂ 3
  let y₄ := PWRecStep y₃ 2
  let y₅ := PWRecStep y₄ 1
  [pair h, pair y₁, pair y₂, pair y₃, pair y₄, pair y₅] =
    [(3, 5), (5, 7), (7, 4), (4, 6), (6, 3), (3, 5)] := by sorry

/- A.1 -/
/-- Departments and recurring requests. -/
theorem paper_departments : (∀ k : ℕ, 1 ≤ k → ∀ S : Finset (PWReader k), S.card = 3 →
    (PWPoolCount 1 S ↔ PWOddGaps S)) ∧
  (∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    (∀ S : Finset (PWReader k), PWOutside k a ⊆ S → (∃ j, j < a ∧ PWDept k a j ⊆ S) →
      PWMinimum (2 * a + 1) Finset.univ (PWAuth S) ↑(4 * k + 1 : ℕ)) ∧ ((∀ i : PWReader k,
      ((PWAuth (PWOutside k a) i).card = r / 2 ∨ (PWAuth (PWOutside k a) i).card = r / 2 + 1) ∧
      ¬ ∃ B : ℝ, PWFeasible (2 * a + 1) {i} (PWAuth (PWOutside k a)) B) ∧
      PWMinimum (2 * k + 1) Finset.univ (PWAuth (PWOutside k a)) ↑(4 * k + 1 : ℕ))) := by sorry

/- A.2 -/
/-- Minimum exceptions for some finite capacity. -/
theorem paper_affordable : ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 →
    2 * k + 1 = r * (2 * a + 1) →
    let good := fun S : Finset (PWReader k) => ∃ B, PWFeasible (2 * a + 1) Finset.univ (PWAuth S) B
    let count := Nat.card {S : Finset (PWReader k) //
      PWOutside k a ⊆ S ∧ (S \ PWOutside k a).card = r + 1 ∧ good S}
    (∀ S, PWOutside k a ⊆ S → (good S → r + 1 ≤ (S \ PWOutside k a).card) ∧
      ((S \ PWOutside k a).card = r + 1 → (good S ↔ PWOddGaps S))) ∧ 0 < count ∧
    count = ((∑ t ∈ Finset.range (a + 1),
      Polynomial.C (Nat.choose (a + t) (2 * t)) * Polynomial.X ^ t : Polynomial ℕ) ^ r).coeff
        ((r + 1) / 2) := by sorry

/-- Minimum exceptions at the original capacity. -/
theorem paper_minimal_pool : ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    let good := fun S : Finset (PWReader k) =>
      PWMinimum (2 * a + 1) Finset.univ (PWAuth S) ↑(4 * k + 1 : ℕ)
    (∀ S : Finset (PWReader k), PWOutside k a ⊆ S → (good S → 2 * r ≤ (S \ PWOutside k a).card) ∧
      ((good S ∧ (S \ PWOutside k a).card = 2 * r) ↔
        ∃ j h : ℕ, j ≤ h ∧ h < a ∧ S = PWPair k a j h)) ∧ Nat.card {S : Finset (PWReader k) //
      PWOutside k a ⊆ S ∧ good S ∧ (S \ PWOutside k a).card = 2 * r} = a * (a + 1) / 2 ∧
    (∀ j h : ℕ, j ≤ h → h < a → ∀ i : ℕ, i < a → ((PWPair k a j h) ∩ (PWDept k a i)).card =
        (if i = j then r else 0) + (if i = h then r else 0)) := by sorry

/-- Three residues in a sliding window. -/
theorem paper_three_residues :
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    ∀ u v : ℕ, u < v → v < 2 * a →
      let S := Finset.univ.filter fun e : PWReader k =>
        e.val % (2 * a + 1) = 2 * a ∨ e.val % (2 * a + 1) = u ∨ e.val % (2 * a + 1) = v
      ∀ t : ℕ, (PWWinSet S (2 * a + 1) t).card = 3 ∧
        (PWOddGaps (PWWinSet S (2 * a + 1) t) ↔ u % 2 = 0 ∧ v % 2 = 1) := by sorry

/-- Choosing pairs after arbitrary outside readers. -/
theorem paper_any_pairs : ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 →
    2 * k + 1 = r * (2 * a + 1) →
    let O := PWOutside k a
    let good := fun S : Finset (PWReader k) => ∃ B, PWFeasible (2 * a + 1) Finset.univ (PWAuth S) B
    (∃ X ⊆ O, X.card = (r + 1) / 2) ∧ ∀ X ⊆ O, X.card = (r + 1) / 2 →
      let added := (X.image fun x => PWAt k (x.val + 1)) ∪
        (X.image fun x => PWAt k (x.val + 2))
      let S := O ∪ added
      S \ O = added ∧ added.card = r + 1 ∧ S.card = 2 * r + 1 ∧ PWOddGaps S ∧ good S ∧
      ∀ U, O ⊆ U → good U → added.card ≤ (U \ O).card := by sorry

/- Theorem 4.1 -/
/-- Advance commitment. -/
theorem paper_commitment : ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    (∀ v : Fin a → ℝ, (∀ j, 0 < v j) → (PWHasAgreement k v Finset.univ ↔ 2 * (r : ℝ) ≤ ∑ j, v j)) ∧
    (a = r → ∀ ε : ℝ, 0 < ε → ε < 1 / ((a : ℝ) - 1) →
      let v : Fin a → ℝ := fun _ => 2 + ε
      let p : Fin a → ℝ := fun _ => 1 / (a : ℝ)
      (∀ J : Finset (Fin a), PWHasAgreement k v J → J = Finset.univ) ∧
      (∃ S : Fin a → PWRegistration k a, (∀ i j, S i j = if j = i then PWDept k a j.val else ∅) ∧
        PWAgreement v Finset.univ p S ∧ ∀ j, 0 < PWRegExpected v p S j) ∧
      PWRegPureNash v (fun _ => (∅ : Finset (PWReader k))) ∧
      (∀ S : PWRegistration k a, PWRegPureNash v S → ∀ j, S j = ∅) ∧
      (∀ (m : Fin a → ℕ) (w : ∀ j, Fin (m j) → ℝ)
         (x : ∀ j, Fin (m j) → Finset (PWReader k)), (∀ j i, 0 < w j i) → (∀ j, (∑ i, w j i) = 1) →
        (PWRegMixedNash v w x ↔ ∀ j i, x j i = ∅))) := by sorry

/-- Volunteering whole departments. -/
theorem paper_volunteer : ∀ v : Fin 2 → ℝ, (∀ j, 6 < v j) →
    let lists : (Fin 2 → Bool) → PWRegistration 7 2 :=
      fun b j => if b j then PWDept 7 2 j.val else ∅
    ∀ b : Fin 2 → Bool, PWRegLegal (lists b) ∧ (PWRegSuccess (lists b) ↔ b 0 = true ∨ b 1 = true) ∧
      ((∀ j (t : Bool), PWRegPayoff v (lists (Function.update b j t)) j ≤
          PWRegPayoff v (lists b) j) ↔ b 0 ≠ b 1) := by sorry

/-- The negotiation over six names. -/
theorem paper_negotiation :
  let H : PWRegistration 7 2 := fun j => if j = 0 then {0, 5, 10} else {3, 8, 13}
  let Z : PWRegistration 7 2 := fun _ => ∅
  let u : Fin 2 → ℝ := fun _ => 7 / 2
  let v : Fin 2 → ℝ := fun j => if j = 0 then 9 / 2 else 5 / 2
  let p : Fin 2 → ℝ := fun j => if j = 0 then 2 / 3 else 1 / 3
  let L : Fin 2 → PWRegistration 7 2 := fun i j => if j = i then PWDept 7 2 j.val else ∅
  (∀ S : PWRegistration 7 2, PWRegLegal S → PWRegSuccess S → 6 ≤ (S 0).card + (S 1).card ∧
    ((S 0).card + (S 1).card = 6 → ((S 0).card = 0 ∧ (S 1).card = 6) ∨
      ((S 0).card = 3 ∧ (S 1).card = 3) ∨ ((S 0).card = 6 ∧ (S 1).card = 0))) ∧
  (PWRegSuccess H ∧ PWRegPureNash u H ∧ PWRegPureNash u Z) ∧
  (∀ S : PWRegistration 7 2, PWRegLegal S → (∀ j, ((S j).card : ℝ) ≤ v j) → ¬ PWRegSuccess S) ∧
  (∀ S : PWRegistration 7 2, PWRegLegal S → ∀ j, S j ≠ ∅ →
    (v j < ((S j).card : ℝ) ∨ (∀ l, l ≠ j → ((S l).card : ℝ) ≤ v l)) →
    PWRegPayoff v S j < PWRegPayoff v (Function.update S j ∅) j) ∧
  (PWRegPureNash v Z ∧ (∀ S : PWRegistration 7 2, PWRegPureNash v S → ∀ j, S j = ∅) ∧
    (∀ (m : Fin 2 → ℕ) (w : ∀ j, Fin (m j) → ℝ)
      (x : ∀ j, Fin (m j) → Finset (PWReader 7)), (∀ j i, 0 < w j i) → (∀ j, (∑ i, w j i) = 1) →
      (PWRegMixedNash v w x ↔ ∀ j i, x j i = ∅))) ∧ PWAuth (PWRegPool Z) 1 = {9} ∧
  PWAgreement v Finset.univ p L ∧ (∀ j, (∑ i, p i * ((L i j).card : ℝ)) = (if j = 0 then 4 else 2) ∧
    PWRegExpected v p L j = 1 / 2) ∧
  (∀ i, PWRegPayoff v (L i) i < PWRegPayoff v (Function.update (L i) i ∅) i) := by sorry

/- Theorem C.1 -/
/-- Delay under private availability. -/
theorem paper_delay : ∀ δ : ℝ, 0 < δ → δ < 1 →
    let lambda0 := Real.log (1 / δ)
    0 < lambda0 ∧ ∃ Cw : ℝ, ∃ Nw : ℕ, 2 ≤ Nw ∧ ∀ r : ℕ, 3 ≤ r → r % 2 = 1 →
      let whole (a : ℕ) := PWDelay a r PWOfferMode.whole false δ
      let ind (a : ℕ) (minimal : Bool) := PWDelay a r PWOfferMode.individual minimal δ
      (∀ a : ℕ, 2 ≤ a →
        IsLeast {H | PWDelayOK (PWSize a r) a r PWOfferMode.whole false δ H} (whole a) ∧
        (∀ minimal : Bool,
          IsLeast {H | PWDelayOK (PWSize a r) a r PWOfferMode.individual minimal δ H}
            (ind a minimal)) ∧
        whole a = ⌈(∑ s ∈ Finset.Icc 2 a, -Real.log (1 - 1 / (2 * (s : ℝ)))) / lambda0⌉₊) ∧
      whole 2 = ind 2 false ∧
      (∀ a : ℕ, Nw ≤ a → |lambda0 * (whole a : ℝ) - (1 / 2) * Real.log a| ≤ Cw) ∧
      (∃ Ci : ℝ, ∃ Ni : ℕ, 2 ≤ Ni ∧ ∀ a : ℕ, Ni ≤ a → ∀ minimal : Bool,
        |lambda0 * (ind a minimal : ℝ) - (1 - 1 / (2 * (r : ℝ))) * Real.log a| ≤ Ci) ∧
      Filter.Tendsto (fun a : ℕ => (ind a false : ℝ) / (whole a : ℝ))
        Filter.atTop (nhds (2 - 1 / (r : ℝ))) := by sorry

/-- Two departments and the extremal sizes of minimal lists. -/
theorem paper_offer_examples : (∀ δ : ℝ, 0 < δ → δ < 1 → ∀ H : ℕ,
    (PWDelayOK 7 2 3 PWOfferMode.whole false δ H ↔ 24 * δ ^ H ≤ 18) ∧
    (PWDelayOK 7 2 3 PWOfferMode.individual false δ H ↔ 24 * δ ^ H ≤ 18)) ∧
  IsLeast {H | PWDelayOK 7 2 3 PWOfferMode.whole false (9 / 10) H} 3 ∧
  IsLeast {H | PWDelayOK 7 2 3 PWOfferMode.individual false (9 / 10) H} 3 ∧
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    let sizes := {n : ℕ | ∃ S : Finset (PWReader k),
      S ⊆ PWNames k a ∧ PWMinimalList a S ∧ S.card = n}
    IsLeast sizes (2 * r) ∧ (PWWidth r ≤ a → IsGreatest sizes (4 * r - 2)) := by sorry

/-- A finite harmonic lower bound. -/
theorem paper_harmonic : ∀ (k a r : ℕ), 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    PWWidth r ≤ a → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ (single minimal : Bool) (H : ℕ), PWDelayOK k a r (some single) minimal δ H →
      let b := a / PWWidth r
      let c := (PWWidth r : ℝ) / (4 * (r : ℝ))
      let s := ∑ i ∈ Finset.Icc 2 b, 1 / (i : ℝ)
      c * s ≤ Real.log (1 / δ) * H ∧ c * (Real.log b - 1) ≤ c * s := by sorry

/-- Indifference at the two-department boundary. -/
theorem paper_indifference : ∀ (k r : ℕ) (δ : ℝ) (H : ℕ),
    1 ≤ k → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * 2 + 1) → 0 < δ → δ < 1 →
    let v := 4 * (r : ℝ)
    let F := PWNames k 2
    let B := fun j : Fin 2 => F \ PWDept k 2 j.val
    (∀ (mode : PWOfferMode) (m : Bool) (μ : PWMechanism k H),
      (mode = PWOfferMode.whole ∨ mode = PWOfferMode.individual) → PWMechanismOK 2 r mode m δ μ →
      PWUtility 2 r δ (μ F) 0 + PWUtility 2 r δ (μ F) 1 ≤ 3 * v / 2 ∧
      (∀ j : Fin 2, δ ^ H * v ≤ PWUtility 2 r δ (μ (B j)) j ∧
        PWUtility 2 r δ (μ (B j)) j ≤ PWUtility 2 r δ (μ F) j) ∧
      ((δ ^ H = 3 / 4 ∨ ∀ A, PWReport 2 mode A → PWOfferSuccess 2 A →
          3 / 4 ≤ ∑ S, PWDiscounted δ (μ A) S) →
        ∀ j : Fin 2, PWUtility 2 r δ (μ (B j)) j = 3 * v / 4 ∧
          PWUtility 2 r δ (μ F) j = 3 * v / 4)) ∧ (δ ^ H ≤ 3 / 4 → ∃ μ : PWMechanism k H,
      PWMechanismOK 2 r PWOfferMode.whole false δ μ ∧ (∀ S t, μ F S t = if t = 0 then
        (if S = PWDept k 2 0 then 1 / 2 else 0) + (if S = PWDept k 2 1 then 1 / 2 else 0) else 0) ∧
      (∀ S t, μ ∅ S t = 0) ∧ ∀ j : Fin 2, (PWDept k 2 j.val).card = 2 * r ∧
        (∀ S t, μ (PWDept k 2 j.val) S t =
          if t = Fin.last H then (if S = PWDept k 2 j.val then 1 else 0) else 0) ∧
        PWUtility 2 r δ (μ F) j = 3 * v / 4 ∧ PWUtility 2 r δ (μ (B j)) j = δ ^ H * v ∧
        0 < PWUtility 2 r δ (μ (PWDept k 2 j.val)) j) := by sorry

/-- An explicit finite bound for individual reports. -/
theorem paper_finite_tree : ∀ r : ℕ, 3 ≤ r → r % 2 = 1 → ∀ countEmpty : Bool, ∃ U : Finset (List ℕ),
      (∀ qs, qs ∈ U ↔ qs.Pairwise (· ≥ ·) ∧ (∀ n ∈ qs, 1 ≤ n ∧ n ≤ 2 * r) ∧
        qs.sum ≤ PWWidth r ∧ (countEmpty = true ∨ qs ≠ [])) ∧ 1 ≤ U.card ∧
      ∀ a : ℕ, 2 ≤ a → ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ minimal : Bool,
        let k := PWSize a r
        let M := (U.card : ℝ)
        let c := (PWWidth r : ℝ) / (4 * (r : ℝ))
        let H := ⌈(c * Real.log a + Real.log M) / Real.log (1 / δ)⌉₊
        PWDelay a r PWOfferMode.individual minimal δ ≤ H ∧
        ∃ μ : PWMechanism k H, PWMechanismOK a r PWOfferMode.individual minimal δ μ ∧
          ∀ A, PWReport a PWOfferMode.individual A → PWOfferSuccess a A →
            let x := ∑ S, PWDiscounted δ (μ A) S
            (a : ℝ) ^ (-c) / M ≤ x ∧ x ≤ 1 := by sorry

/- Theorem D.1 -/
/-- An unused name. -/
theorem paper_erasure : ∀ r : ℕ, 3 ≤ r → r % 2 = 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
    let v := 4 * (r : ℝ)
    let K := (PWWidth r : ℝ)
    let lambda0 := Real.log (1 / δ)
    let ind (a : ℕ) (η : ℝ) := PWTrace a r PWOfferMode.individual δ η
    let single (a : ℕ) (η : ℝ) := PWTrace a r PWOfferMode.single δ η
    (∀ a : ℕ, 2 ≤ a → ∀ η : ℝ, 0 ≤ η →
      IsLeast {H | PWTraceOK (PWSize a r) a r PWOfferMode.individual δ η H} (ind a η) ∧
      IsLeast {H | PWTraceOK (PWSize a r) a r PWOfferMode.single δ η H} (single a η)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ a : ℕ, N ≤ a → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        let scale := Real.log a + PWTraceCutoff a η
        c * scale ≤ (ind a η : ℝ) ∧ (ind a η : ℝ) ≤ C * scale) ∧
    (∀ γ : ℝ, 0 < γ → ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ a : ℕ, N ≤ a →
        ((K - 1) / v + γ) * Real.log a - C ≤ lambda0 * (ind a ((a : ℝ) ^ (-γ)) : ℝ)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ a : ℕ, N ≤ a → ∀ η : ℝ, (a : ℝ) ^ (-1 / v) ≤ η →
        |lambda0 * (single a η : ℝ) - (K / v) * Real.log a| ≤ C) := by sorry

/-- A bound using the exact number of minimal lists. -/
theorem paper_exact_names : ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    let M := (PWLists a true (PWNames k a)).card
    2 ≤ M ∧ M ≤ (∑ j ∈ Finset.Icc 1 (PWWidth r), Nat.choose (2 * r * a) j) ∧
    ∀ δ η : ℝ, 0 < δ → δ < 1 → 0 < η → η ≤ 1 →
      (∀ H : ℕ, δ ^ H ≤ η / (M : ℝ) → PWTraceOK k a r PWOfferMode.individual δ η H) ∧
      IsLeast {H : ℕ | δ ^ H ≤ η / (M : ℝ)}
        ⌈Real.log ((M : ℝ) / η) / Real.log (1 / δ)⌉₊ := by sorry

/-- Lower bounds with a single offer per department. -/
theorem paper_single_lower : ∀ r : ℕ, 3 ≤ r → r % 2 = 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
    let v := 4 * (r : ℝ)
    let K := (PWWidth r : ℝ)
    let lambda0 := Real.log (1 / δ)
    let single (a : ℕ) (η : ℝ) := PWTrace a r PWOfferMode.single δ η
    (∀ a : ℕ, PWWidth r ≤ a → ∀ η : ℝ, 0 ≤ η →
      K / v * (Real.log a - Real.log (2 * K)) ≤ lambda0 * (single a η : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ a : ℕ, N ≤ a → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        c * (Real.log a + PWTraceCutoff a η) ≤ (single a η : ℝ)) ∧
    (∀ γ : ℝ, 0 < γ → ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℕ, PWWidth r ≤ a → ((K - 1) / v + γ) * Real.log a - C ≤
          lambda0 * (single a ((a : ℝ) ^ (-γ)) : ℝ)) := by sorry

/- §6.1 -/
/-- A second question without refusals. -/
theorem paper_second_question : ∀ k : ℕ, 1 ≤ k →
    let A := PWAuth (Finset.univ : Finset (PWReader k))
    let B : ℝ := (4 * k + 1 : ℕ)
    let w := k + 1
    (∀ D : ℕ, 1 ≤ D → ∀ a r d, PWLegal 3 Finset.univ a → PWRefusals none r →
      PWPath 2 A B ↑w (PWExact D) a r d → ∀ T : ℕ,
        let first := PWSum (fun t => ∑ i, (d t).first i) T
        let checks := PWSum (fun t => ∑ i, ((d t).own i + (d t).give i + (d t).back i)) T
        let handovers := PWSum (fun t => ∑ i, ((d t).give i + (d t).back i)) T
        let used := first + checks + handovers
        let idle := 2 * (w * T) - used
        let pending := first - checks
        first = w * T ∧ checks ≤ first ∧ used ≤ 2 * (w * T) ∧
          handovers + idle = pending ∧ pending ≤ w * D) ∧
    ∃ p : PWTaskPolicy k, PWSchedule 2 3 none A B ↑w (PWExact 4) p ∧
      ∀ a r, PWLegal 3 Finset.univ a → PWRefusals none r →
        let d := p a r
        (∀ t i, (d t).first i = (if i ∈ PWActive (d t).holder then 1 else 0) ∧
          (d t).own i = (if 0 < PWSum (fun u => (d u).first i) t then (d t).first i else 0) ∧
          (d t).give i = 0 ∧ (d t).back i = 0) ∧ ∀ (i : PWReader k) (s : ℕ),
          1 ≤ ∑ t ∈ Finset.Ico s (s + 4), if i ∈ PWActive (d t).holder then 1 else 0 := by sorry

open scoped ENNReal
/-- Expected work over generations. -/
theorem paper_work :
  let initial (q : ℕ) (h : ℝ) := (q : ℝ) * h
  let total (q : ℕ) (h μ : ℝ) := initial q h / (1 - μ)
  let later (q : ℕ) (h μ : ℝ) := total q h μ - initial q h
  (∀ (q : ℕ) (h μ : ℝ), 0 ≤ h → 0 ≤ μ → μ < 1 → ∀ (p x : ℕ → ℕ → ℝ≥0∞) (c : ℕ → ℕ → ℕ → ℝ≥0∞),
      (∀ j i, p j i ≤ 1) → (∀ i, p 0 i = if i < q then 1 else 0) →
      (∀ j i, (∑' l, c j i l) = p j i * ENNReal.ofReal μ) →
      (∀ j i, x j i = p j i * ENNReal.ofReal h) → (∀ j l, p (j + 1) l = ∑' i, c j i l) →
      let hours (j : ℕ) := ∑' i, x j i
      (∀ j, (∑' i, p j i) = ENNReal.ofReal ((q : ℝ) * μ ^ j)) ∧ (hours 0).toReal = initial q h ∧
      (∑' j, hours j) ≠ ∞ ∧ (∑' j, hours j).toReal = initial q h * ∑' j : ℕ, μ ^ j ∧
      (∑' j, hours j).toReal = total q h μ ∧ (∑' j, hours (j + 1)).toReal = later q h μ) ∧
  (initial 30 2 = 60 ∧ initial (2 * 30) (2 / 2) = 60 ∧
    total 30 2 (1 / 4) = 80 ∧ total (2 * 30) (2 / 2) (1 / 2) = 120 ∧
    total 30 2 (1 / 4) < 100 ∧ 100 < total (2 * 30) (2 / 2) (1 / 2) ∧
    later 30 2 (1 / 4) = 20 ∧ later (2 * 30) (2 / 2) (1 / 2) = 60 ∧
    15 ≤ total 30 2 (1 / 4) ∧ (10 : ℝ) < 15) := by sorry

open MeasureTheory
open scoped ENNReal
/-- Work on a probability space. -/
theorem paper_work_process : ∀ (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (q : ℕ) (h μ : ℝ), 0 ≤ h → 0 ≤ μ → μ < 1 → ∀ (live : ℕ → ℕ → Set Ω) (hours : ℕ → ℕ → Ω → ℝ≥0∞)
      (parent : ℕ → ℕ → Ω → ℕ), (∀ j i, MeasurableSet (live j i)) →
      (∀ i, live 0 i = if i < q then Set.univ else ∅) → (∀ j i, Measurable (hours j i)) →
      (∀ j i ω, ω ∉ live j i → hours j i ω = 0) → (∀ j l, Measurable (parent j l)) →
      (∀ j l ω, ω ∈ live (j + 1) l → ω ∈ live j (parent j l ω)) →
      let edge (j i l : ℕ) := live (j + 1) l ∩ {ω | parent j l ω = i}
      ((∀ j i, (∫⁻ ω in live j i, hours j i ω ∂ν) = ν (live j i) * ENNReal.ofReal h) ∨
        (∀ j, (∑' i, ∫⁻ ω in live j i, hours j i ω ∂ν) = (∑' i, ν (live j i)) * ENNReal.ofReal h)) →
      ((∀ j i, (∫⁻ ω in live j i, ∑' l, (edge j i l).indicator (1 : Ω → ℝ≥0∞) ω ∂ν) =
          ν (live j i) * ENNReal.ofReal μ) ∨
        (∀ j, (∑' i, ∫⁻ ω in live j i, ∑' l, (edge j i l).indicator (1 : Ω → ℝ≥0∞) ω ∂ν) =
          (∑' i, ν (live j i)) * ENNReal.ofReal μ)) →
      let work (j : ℕ) (ω : Ω) := ∑' i, hours j i ω
      let expected := ∫⁻ ω, ∑' j, work j ω ∂ν
      (∀ j, (∫⁻ ω, ∑' i, (live j i).indicator (1 : Ω → ℝ≥0∞) ω ∂ν) =
        ENNReal.ofReal ((q : ℝ) * μ ^ j)) ∧ expected ≠ ∞ ∧
      expected = ENNReal.ofReal ((q : ℝ) * h / (1 - μ)) ∧
      expected.toReal = (q : ℝ) * h * ∑' j : ℕ, μ ^ j ∧ (∫⁻ ω, work 0 ω ∂ν).toReal = (q : ℝ) * h ∧
      (∫⁻ ω, ∑' j : ℕ, work (j + 1) ω ∂ν).toReal = (q : ℝ) * h / (1 - μ) - (q : ℝ) * h := by sorry

/- Theorem 6.1 -/
/-- A finite deadline with a right of refusal. -/
theorem paper_followup : ∀ (k g : ℕ) (A : PWReader k → Finset (PWReader k)) (B : ℝ) (L : ℕ) (rate : ℝ),
    1 ≤ k → 3 ≤ g → PWAllowable A → 1 ≤ L → 0 ≤ rate ∧ rate ≤ (k : ℝ) + 1 →
    let possible := ∃ D : ℕ, 1 ≤ D ∧ ∃ p : PWTaskPolicy k,
      PWSchedule 2 g (some L) A B rate (PWExact D) p
    let bound := rate ≤ (k : ℝ) + 1 - 1 / (2 * (L : ℝ))
    (possible ↔ (∃ B₀ : ℝ, B₀ ≤ B ∧ PWMinimum g Finset.univ A B₀) ∧ bound) ∧
    (possible ↔ PWFeasible g Finset.univ A B ∧ bound) := by sorry

/-- Three readers with daily refusals. -/
theorem paper_three : ∀ (g : ℕ) (A : PWReader 1 → Finset (PWReader 1)) (B rate : ℝ),
    3 ≤ g → PWAllowable A → PWFeasible g Finset.univ A B → 0 ≤ rate → rate ≤ 3 / 2 →
    ∃ p : PWTaskPolicy 1, PWSchedule 2 g (some 1) A B rate (PWExact 21) p := by sorry

/-- Five readers at 29 arrivals per ten rounds. -/
theorem paper_five :
  let A := PWAuth (Finset.univ : Finset (PWReader 2))
  let feasible := fun D : ℕ => ∃ p : PWTaskPolicy 2,
    PWSchedule 2 3 (some 5) A 9 (29 / 10) (PWExact D) p
  (∀ t : ℕ, PWDemand (29 / 10) t = (if t % 10 = 0 then 2 else 3)) ∧
  (∃ p : PWTaskPolicy 2, PWSchedule 2 3 (some 5) A 9 (29 / 10) (PWExact 24) p ∧
    ∀ a r, PWLegal 3 Finset.univ a → PWLegal 5 Finset.univ r → PWOffered r (p a r) →
      ∀ i, PWExact 19 (PWReturned r i) (fun t => (p a r t).back i)) ∧ ¬ feasible 1 ∧
  ∃ D : ℕ, 2 ≤ D ∧ D ≤ 24 ∧ feasible D ∧ ∀ d : ℕ, 1 ≤ d → feasible d → D ≤ d := by sorry

/-- One-slot handovers restore the full rate. -/
theorem paper_one_slot : ∀ (k g : ℕ) (A : PWReader k → Finset (PWReader k)) (B : ℝ) (L : ℕ),
    1 ≤ k → 3 ≤ g → PWAllowable A → 1 ≤ L → ∀ w : PWPolicy k, PWCausal w →
      (∀ a, PWLegal g Finset.univ a → (∀ t i, a t = some i → w a t ∈ A i) ∧
        ∃ X, PWBoundedLoads (w a) X B) →
      ∃ p : PWTaskPolicy k, PWSchedule 1 g (some L) A B ↑(k + 1 : ℕ) (PWExact 1) p ∧
        ∀ a r t, (p a r t).holder = w a t ∧
          ∀ i, (p a r t).first i = if i ∈ PWActive (w a t) then 1 else 0 := by sorry

/-- A deadline uniform over all feasible rosters. -/
theorem paper_uniform_blocks : ∀ (k L : ℕ) (B : ℝ), 1 ≤ k → 1 ≤ L → (2 ≤ k ∨ 2 ≤ L) →
    ∃ m : ℕ, 1 ≤ m ∧
      let n := 2 * k + 1
      let T := 2 * L * m
      let D := (4 * m + n + 1) * T
      1 ≤ D ∧ (n : ℝ) * n + (n - 1 : ℝ) * B < (L : ℝ) * m ∧
      ∀ (g : ℕ) (A : PWReader k → Finset (PWReader k)) (rate : ℝ) (w : PWPolicy k),
        3 ≤ g → PWAllowable A → PWCausal w → (∀ a, PWLegal g Finset.univ a →
          (∀ t i, a t = some i → w a t ∈ A i) ∧ ∃ X, PWBoundedLoads (w a) X B) →
        0 ≤ rate → rate ≤ (k : ℝ) + 1 - 1 / (2 * (L : ℝ)) →
        ∃ p : PWTaskPolicy k, PWSchedule 2 g (some L) A B rate (PWExact D) p ∧
          ∀ a r, PWLegal g Finset.univ a → PWLegal L Finset.univ r → PWOffered r (p a r) →
            (∀ t, (p a r t).holder = w a t) ∧
            ∀ i, PWExact (2 * T - 1) (PWReturned r i) (fun t => (p a r t).back i) := by sorry

/-- The block construction for a finite deadline. -/
theorem paper_general_deadline : ∀ (k g L : ℕ) (A : PWReader k → Finset (PWReader k)) (B rate : ℝ),
    1 ≤ k → 3 ≤ g → 1 ≤ L → (2 ≤ k ∨ 2 ≤ L) → PWAllowable A → PWFeasible g Finset.univ A B →
    0 ≤ rate → rate ≤ (k : ℝ) + 1 - 1 / (2 * (L : ℝ)) → ∃ m : ℕ, 1 ≤ m ∧
      let T := 2 * L * m
      let D := (4 * m + (2 * k + 1) + 1) * T
      1 ≤ D ∧ ∃ p : PWTaskPolicy k, PWSchedule 2 g (some L) A B rate (PWExact D) p ∧
        ∀ a r, PWLegal g Finset.univ a → PWLegal L Finset.univ r → PWOffered r (p a r) →
          ∀ i, PWExact (2 * T - 1) (PWReturned r i) (fun t => (p a r t).back i) := by sorry

/-- Next-day handovers for three readers. -/
theorem paper_three_low : ∀ (g : ℕ) (A : PWReader 1 → Finset (PWReader 1)) (B rate : ℝ),
    3 ≤ g → PWAllowable A → 0 ≤ rate → rate ≤ 1 → ∀ w : PWPolicy 1, PWCausal w →
      (∀ a, PWLegal g Finset.univ a → (∀ t i, a t = some i → w a t ∈ A i) ∧
        ∃ X, PWBoundedLoads (w a) X B) →
      ∃ p : PWTaskPolicy 1, PWSchedule 2 g (some 1) A B rate (PWExact 1) p ∧
        ∀ a r t, (p a r t).holder = w a t ∧ ∀ i, (p a r t).own i = 0 ∧
            (p a r (t + 1)).give i = (p a r t).first i - PWReturned r i t ∧
            (p a r (t + 1)).back i = PWReturned r i t := by sorry

/-- Personal queue sizes. -/
theorem paper_queue_sizes : ∀ A S q : ℕ → ℕ, q 0 = 0 →
    (∀ t, q (t + 1) = q t - S t + A t) → (∀ t, S t ≤ 1) → (∀ C : ℕ, (∀ a b, a ≤ b →
      (∑ t ∈ Finset.Ico a b, A t) ≤ (∑ t ∈ Finset.Ico a b, S t) + C) → ∀ t, q t ≤ C + 1) ∧
    (∀ T m n : ℕ, 0 < T → 1 ≤ n → ∀ R z : ℕ → ℕ,
      let G := fun (f : ℕ → ℕ) j => ∑ u ∈ Finset.range T, f (j * T + u)
      (∀ t, A t + R t ≤ S t + 2 * z t) → (∀ j, G z j ≤ m) → (∀ a b, a ≤ b →
        2 * (∑ j ∈ Finset.Ico a b, G z (j + 1)) ≤ (∑ j ∈ Finset.Ico a b, G R j) + (n - 1)) →
      (∀ t, q t ≤ 4 * m + n) ∧ (T = 10 → m = 1 → n = 5 →
        (∀ j u, u < T → 0 < z (j * T + u) → ∀ v < u, R (j * T + v) = 0) → ∀ t, q t ≤ 7)) := by sorry

/-- Queue sizes along the constructed schedules. -/
theorem paper_five_backlog : (∀ (k L : ℕ) (B : ℝ), 1 ≤ k → 1 ≤ L → (2 ≤ k ∨ 2 ≤ L) →
    ∃ m : ℕ, 1 ≤ m ∧
      let n := 2 * k + 1
      let T := 2 * L * m
      let D := (4 * m + n + 1) * T
      1 ≤ D ∧ (n : ℝ) * n + (n - 1 : ℝ) * B < (L : ℝ) * m ∧
      ∀ (g : ℕ) (A : PWReader k → Finset (PWReader k)) (rate : ℝ) (w : PWPolicy k),
        3 ≤ g → PWAllowable A → PWCausal w → (∀ a, PWLegal g Finset.univ a →
          (∀ t i, a t = some i → w a t ∈ A i) ∧ ∃ X, PWBoundedLoads (w a) X B) →
        0 ≤ rate → rate ≤ (k : ℝ) + 1 - 1 / (2 * (L : ℝ)) →
        ∃ p : PWTaskPolicy k, PWSchedule 2 g (some L) A B rate (PWExact D) p ∧
          ∀ a r, PWLegal g Finset.univ a → PWLegal L Finset.univ r → PWOffered r (p a r) →
            (∀ t, (p a r t).holder = w a t) ∧
            ∀ i, PWExact (2 * T - 1) (PWReturned r i) (fun t => (p a r t).back i) ∧
              (∀ t, (p a r t).give i = 0) ∧
              ∀ b, PWSum (fun t => (p a r t).first i - PWReturned r i t) b -
                PWSum (fun t => (p a r t).own i + (p a r t).give i) b ≤ 4 * m + n) ∧
  (let A := PWAuth (Finset.univ : Finset (PWReader 2))
   ∃ p : PWTaskPolicy 2, PWSchedule 2 3 (some 5) A 9 (29 / 10) (PWExact 24) p ∧
     ∀ a r, PWLegal 3 Finset.univ a → PWLegal 5 Finset.univ r → PWOffered r (p a r) →
       ∀ i, PWExact 19 (PWReturned r i) (fun t => (p a r t).back i) ∧ (∀ t, (p a r t).give i = 0) ∧
         ∀ b, PWSum (fun t => (p a r t).first i - PWReturned r i t) b -
           PWSum (fun t => (p a r t).own i + (p a r t).give i) b ≤ 7) := by sorry

/-- Individual deadlines in arrival order. -/
theorem paper_fifo :
  let onDay (f : ℕ → ℕ) (t j : ℕ) := PWSum f t ≤ j ∧ j < PWSum f (t + 1)
  let fifo (D : ℕ) (A S : ℕ → ℕ) :=
    (∀ t j, onDay A t j → ∃! u, t + 1 ≤ u ∧ u ≤ t + D ∧ onDay S u j) ∧
    (∀ u j, onDay S u j → ∃! t, t + 1 ≤ u ∧ u ≤ t + D ∧ onDay A t j)
  (∀ D A S, PWExact D A S ↔ fifo D A S) ∧
  (∀ (k c g D : ℕ) (mode : Option ℕ) (A : PWReader k → Finset (PWReader k))
      (B rate : ℝ) (p : PWTaskPolicy k), PWSchedule c g mode A B rate (PWExact D) p ↔
      PWSchedule c g mode A B rate (fifo D) p) := by sorry

/-- From reservations to exact service. -/
theorem paper_realize : ∀ (k c g : ℕ) (mode : Option ℕ) (A : PWReader k → Finset (PWReader k))
    (B rate : ℝ) (D : ℕ), 1 ≤ D → ∀ p : PWTaskPolicy k, PWSchedule c g mode A B rate (PWCover D) p →
    ∃ q : PWTaskPolicy k, PWSchedule c g mode A B rate (PWExact D) q ∧
      ∀ a r t, (q a r t).holder = (p a r t).holder ∧ (q a r t).first = (p a r t).first ∧
        ∀ i, (q a r t).own i ≤ (p a r t).own i ∧ (q a r t).give i ≤ (p a r t).give i ∧
          (q a r t).back i ≤ (p a r t).back i := by sorry

/-- Figure 3, workers A, B and C at positions 0, 2 and 4. -/
theorem paper_handover_example :
  let row := fun (a b c : ℕ) (i : PWReader 2) =>
    if i.val = 0 then a else if i.val = 2 then b else if i.val = 4 then c else 0
  let route := fun (a b : ℕ) (i j : PWReader 2) => if i.val = a ∧ j.val = b then 1 else 0
  let ordinary : PWDay 2 := (0, row 1 1 1, row 1 1 1, row 0 0 0, row 0 0 0)
  let low : PWDay 2 := (0, row 0 1 1, row 0 1 1, row 0 0 0, row 0 1 0)
  let double : PWDay 2 := (0, row 2 0 1, row 0 0 1, row 0 0 0, row 1 0 0)
  let shown := fun (q : ℕ) (d : PWDay 2) (h : PWReader 2 → PWReader 2 → ℕ) =>
    PWDayOK 2 q d ∧ (∀ i, h i i = 0) ∧ (∀ i, (∑ j, h i j) = d.give i + d.back i) ∧
      (∀ j, d.first j + d.own j + 2 * (∑ i, h i j) = if j ∈ PWActive d.holder then 2 else 0)
  shown 3 ordinary (fun _ _ => 0) ∧ shown 2 low (route 2 0) ∧ shown 3 double (route 0 2) ∧
    (∑ i, low.first i) + (∑ i, double.first i) = 5 := by sorry

end ProtectiveWithdrawal.Cards
