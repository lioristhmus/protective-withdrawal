module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

/-!
# Eligibility and recurring relief on an odd cycle

Theorem 3.1 of Lior Isthmus, *When Protection Requires Withdrawal*, v1.0.

On a cycle of n = 2k + 1 readers (k ≥ 1), a holder is chosen each round.
Readers at odd clockwise distance from the holder rest, losing up to k + 1
units of load. Everyone else works and gains k. Requests come from R and are at
least g rounds apart (g ≥ 3). Each calls for an authorized holder at once.
One causal policy must bound every load on every legal stream.

Finite capacity is possible exactly when g times the number of authorized
holders is at least n for each reader in R. The minimum then exists and is
at most 4k(k + 1), even for restricted R by the construction in Section 3.2.

If everyone may ask, the minimum is at least 4k + 1 whenever it exists.
Equality holds exactly when each window of g consecutive positions meets
every reader's authorized set. A singleton has gap n. An empty set fails.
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
def PWAllowable {k : ℕ} (A : PWReader k → Finset (PWReader k)) : Prop :=
  ∀ i, ∀ e ∈ A i, PWDist e i % 2 = 1

/-- The first request is unrestricted in time. All requests come from R,
and the spacing applies even to requests from different readers. -/
def PWLegal {k : ℕ} (g : ℕ) (R : Finset (PWReader k)) (a : PWStream k) : Prop :=
  (∀ t i, a t = some i → i ∈ R) ∧
  (∀ s t, s < t → a s ≠ none → a t ≠ none → s + g ≤ t)

/-- Today's choice can use today's request and the entire past. -/
def PWCausal {k : ℕ} (policy : PWPolicy k) : Prop :=
  ∀ (a b : PWStream k) (t : ℕ), (∀ s ≤ t, a s = b s) → policy a t = policy b t

/-- Loads start at zero. Natural subtraction discards unused recovery. -/
def PWBoundedLoads {k : ℕ} (e : ℕ → PWReader k) (X : ℕ → PWReader k → ℕ)
    (B : ℝ) : Prop :=
  (∀ i, X 0 i = 0) ∧
  (∀ t i, X (t + 1) i = X t i + k -
    (if PWDist (e t) i % 2 = 1 then 2 * k + 1 else 0)) ∧
  (∀ t i, (X t i : ℝ) ≤ B)

/-- A single causal policy respects all requests and the same capacity
on every legal stream. Ordinary rounds permit any holder. -/
def PWFeasible {k : ℕ} (g : ℕ) (R : Finset (PWReader k))
    (A : PWReader k → Finset (PWReader k)) (B : ℝ) : Prop :=
  ∃ policy : PWPolicy k, PWCausal policy ∧
    ∀ a, PWLegal g R a →
      (∀ t i, a t = some i → policy a t ∈ A i) ∧
      ∃ X, PWBoundedLoads (policy a) X B

/-- B is attained and is least among feasible real capacities. -/
def PWMinimum {k : ℕ} (g : ℕ) (R : Finset (PWReader k))
    (A : PWReader k → Finset (PWReader k)) (B : ℝ) : Prop :=
  PWFeasible g R A B ∧ ∀ C : ℝ, PWFeasible g R A C → B ≤ C

/-- For each reader, every clockwise window of g positions contains
an authorized holder. Windows may wrap around more than once. -/
def PWWindow {k : ℕ} (g : ℕ) (A : PWReader k → Finset (PWReader k)) : Prop :=
  ∀ (i : PWReader k) (t : ℕ), ∃ d : ℕ, d < g ∧
    (⟨(t + d) % (2 * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : PWReader k) ∈ A i

/-- A count test for the existence of a uniform finite capacity, attainment
and an upper bound for any requester set, and a sharp lower bound with its
window criterion when every reader may ask. -/
theorem recurring_relief :
  ∀ (k g : ℕ) (A : PWReader k → Finset (PWReader k)),
    1 ≤ k → 3 ≤ g → PWAllowable A →
    (∀ R : Finset (PWReader k),
      ((∃ B : ℝ, PWFeasible g R A B) ↔ ∀ i ∈ R, 2 * k + 1 ≤ g * (A i).card) ∧
      ((∃ B : ℝ, PWFeasible g R A B) →
        ∃ B : ℝ, PWMinimum g R A B ∧ B ≤ ((4 * k * (k + 1) : ℕ) : ℝ))) ∧
    (∀ B : ℝ, PWMinimum g Finset.univ A B → ((4 * k + 1 : ℕ) : ℝ) ≤ B) ∧
    (PWMinimum g Finset.univ A ((4 * k + 1 : ℕ) : ℝ) ↔ PWWindow g A) := by
  sorry

end ProtectiveWithdrawal.Cards
