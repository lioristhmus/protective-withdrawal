module

public import ProtectiveWithdrawal.Cards.Definitions.D_eligibility_v1
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- The reader at clockwise position t, reducing modulo the cycle length. -/
def PWAt (k t : ℕ) : PWReader k :=
  ⟨t % (2 * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Members of the available pool who give reader i a break. -/
def PWAuth {k : ℕ} (S : Finset (PWReader k)) (i : PWReader k) : Finset (PWReader k) :=
  S.filter fun e => PWDist e i % 2 = 1

/-- Every clockwise gap between successive members of S has odd length.
For a singleton the gap is one full turn. -/
def PWOddGaps {k : ℕ} (S : Finset (PWReader k)) : Prop :=
  ∀ t d : ℕ, 0 < d → d ≤ 2 * k + 1 →
    PWAt k t ∈ S → PWAt k (t + d) ∈ S →
    (∀ j : ℕ, 0 < j → j < d → PWAt k (t + j) ∉ S) → d % 2 = 1

/-- Readers at the last position of each block of length 2a+1. -/
def PWOutside (k a : ℕ) : Finset (PWReader k) :=
  Finset.univ.filter fun e : PWReader k => e.val % (2 * a + 1) = 2 * a

/-- The two residue classes assigned to department j for j < a. -/
def PWDept (k a j : ℕ) : Finset (PWReader k) :=
  Finset.univ.filter fun e : PWReader k =>
    e.val % (2 * a + 1) = 2 * j ∨ e.val % (2 * a + 1) = 2 * j + 1

/-- The outside readers together with offsets 2j and 2h+1 in each block.
The ordering condition on j and h is imposed separately. -/
def PWPair (k a j h : ℕ) : Finset (PWReader k) :=
  Finset.univ.filter fun e : PWReader k =>
    e.val % (2 * a + 1) = 2 * a ∨
    e.val % (2 * a + 1) = 2 * j ∨ e.val % (2 * a + 1) = 2 * h + 1

/-- Each requester has an authorized name in every window of length g. -/
def PWPoolWindow {k : ℕ} (g : ℕ) (S : Finset (PWReader k)) : Prop :=
  PWWindow g (PWAuth S)

/-- Each requester has at least r authorized names in S. -/
def PWPoolCount {k : ℕ} (r : ℕ) (S : Finset (PWReader k)) : Prop :=
  ∀ i, r ≤ (PWAuth S i).card

/-- Distinct members of S in the g consecutive positions starting at t. -/
def PWWinSet {k : ℕ} (S : Finset (PWReader k)) (g t : ℕ) : Finset (PWReader k) :=
  S ∩ ((Finset.range g).image fun d => PWAt k (t + d))

end ProtectiveWithdrawal.Cards
