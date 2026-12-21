module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Position in block t of department j, with p = 0 for its even offset
and p = 1 for its odd offset. The block and offset bounds are imposed by callers. -/
def PWSlot (k a t j : ℕ) (p : ℕ) : PWReader k :=
  PWAt k (t * (2 * a + 1) + 2 * j + p)

/-- Four department indices per block, in the order P, L, U, Q.
The two pairs may share their even member or their odd member or both. -/
abbrev PWPlan (a r : ℕ) := (Fin r × Fin 4) → Fin a

/-- The next block in cyclic order. -/
def PWNext {r : ℕ} (t : Fin r) : Fin r :=
  ⟨(t.val + 1) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)⟩

/-- The six comparisons on selected indices, independent of the other offers. -/
def PWCoherent {a r : ℕ} (c : PWPlan a r) : Prop :=
  ∀ t : Fin r,
    c (t, 0) ≤ c (t, 2) ∧ c (t, 1) ≤ c (t, 3) ∧
    c (t, 0) ≤ c (t, 1) ∧ c (t, 2) ≤ c (t, 3) ∧
    c (PWNext t, 0) ≤ c (t, 2) ∧ c (PWNext t, 1) ≤ c (t, 3)

/-- The names selected by the two pairs in each block, counting each name once. -/
def PWSelected (k : ℕ) {a r : ℕ} (c : PWPlan a r) : Finset (PWReader k) :=
  Finset.univ.image fun u : Fin r × Fin 4 =>
    PWSlot k a u.1.val (c u).val (u.2.val % 2)

/-- The first flag records coincidence of the evens, the second of the odds. -/
def PWPattern {a r : ℕ} (c : PWPlan a r) : Fin r → Bool × Bool :=
  fun t => (decide (c (t, 0) = c (t, 2)), decide (c (t, 1) = c (t, 3)))

end ProtectiveWithdrawal.Cards
