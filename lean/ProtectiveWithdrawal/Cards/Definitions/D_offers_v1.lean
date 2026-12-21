module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Readers whose names require a departmental offer. -/
def PWNames (k a : ℕ) : Finset (PWReader k) :=
  (PWOutside k a)ᶜ

/-- Number of registrations charged to department j. -/
def PWCharge {k : ℕ} (a : ℕ) (S : Finset (PWReader k)) (j : Fin a) : ℕ :=
  (S ∩ PWDept k a j.val).card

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
def PWSize (a r : ℕ) : ℕ :=
  (r * (2 * a + 1)) / 2

/-- The expression K used for the size bound in Appendix C. -/
def PWWidth (r : ℕ) : ℕ :=
  4 * r - 2

end ProtectiveWithdrawal.Cards
