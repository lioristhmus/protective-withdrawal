module

public import Mathlib.Data.Finset.Max

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- The oldest eligible source date, if there is one. -/
def PWFront (Q : Finset ℕ) (E : ℕ → Bool) : Option ℕ :=
  let pool := Q.filter fun d => E d = true
  if h : pool.Nonempty then some (pool.min' h) else none

/-- Remove today's selection, then add today's date if a task enters. -/
def PWAfter (Q : Finset ℕ) (pick : Option ℕ) (t : ℕ) (enter : Bool) : Finset ℕ :=
  let rest := match pick with
    | none => Q
    | some d => Q.erase d
  if enter then insert t rest else rest

/-- A dated queue starts empty. At the start of day t the queue is Q t.
Service selects the oldest eligible task before today's possible entry. -/
def PWWaiting (enter : ℕ → Bool) (eligible : ℕ → ℕ → Bool)
    (Q : ℕ → Finset ℕ) (svc : ℕ → Option ℕ) : Prop :=
  Q 0 = ∅ ∧
  (∀ t, svc t = PWFront (Q t) (eligible t)) ∧
  (∀ t, Q (t + 1) = PWAfter (Q t) (svc t) t (enter t))

end ProtectiveWithdrawal.Cards
