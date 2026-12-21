module

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Section 3.1. With both exclusions, only 9 can receive the allowance
when 1 requests a break. Even with arbitrary choices on other dates,
the loads at the two ends of the edge (8, 9) cannot stay bounded. -/
def T_both_rules : Prop :=
  let U : List Nat := [0, 1, 5, 6, 10, 11]
  let V : List Nat := [2, 3, 7, 8, 12, 13]
  let Z := fun (e i : Fin 15) =>
    ([1, 3, 5, 7, 9, 11, 13] : List Nat).contains ((i.val + 15 - e.val) % 15)
  let eligible := fun e : Fin 15 => e.val ∉ U ∧ e.val ∉ V ∧ Z e 1 = true
  (∀ e : Fin 15, eligible e ↔ e = 9) ∧
  ∀ (holder : Nat → Fin 15) (X : Nat → Fin 15 → Nat),
    (∀ j : Nat, eligible (holder (5 * j))) →
    (∀ i : Fin 15, X 0 i = 0) →
    (∀ (t : Nat) (i : Fin 15), X (t + 1) i =
      if Z (holder t) i then X t i - 8 else X t i + 7) →
    (∀ j : Nat, 10 * j ≤ X (5 * j) 8 + X (5 * j) 9) ∧
    (∀ B : Nat, ∃ t : Nat, B < X t 8 ∨ B < X t 9)

end ProtectiveWithdrawal.Cards
