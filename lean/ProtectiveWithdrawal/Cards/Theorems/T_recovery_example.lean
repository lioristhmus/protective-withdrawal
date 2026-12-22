module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- The coordinate changes preserve break membership with the indicated
changes of label. The ordinary round has strict slack at reader 1.
The four rows of the table meet the prefix and final bounds, and reader
1 forces the displayed five-round trajectory for readers 8 and 9 when
the table is applied at the stated envelope in the original coordinates. -/
def T_recovery_example : Prop :=
  let h : PWRecState := fun i =>
    if i.val < 12 then (if i.val % 2 = 0 then 3 else 5)
    else if i.val = 12 then 2 else if i.val = 13 then 4 else 1
  let row (e : PWReader 7) : PWReader 7 × PWReader 7 × PWReader 7 × PWReader 7 :=
    if e.val < 4 then
      if e.val % 2 = 0 then (e + 1, e + 2, e + 3, e + 4)
      else (0, e + 1, e + 2, e + 3)
    else if e.val % 2 = 0 then (0, 3, 2, 1) else (4, 3, 2, 1)
  (∀ c e i : PWReader 7,
    PWDist (PWAt 7 (c.val + e.val)) (PWAt 7 (c.val + i.val)) % 2 = PWDist e i % 2) ∧
  (∀ c e i : PWReader 7,
    PWDist (PWAt 7 (c.val + 16 - e.val)) (PWAt 7 (c.val + 15 - i.val)) % 2 =
      PWDist e i % 2) ∧
  (∀ i, PWRecStep h 0 i ≤ h (PWAt 7 (i.val + 1))) ∧
  (h 1 = 5 ∧ PWRecStep h 0 1 = 2 ∧ PWRecStep h 0 1 < h 2 ∧ h 2 = 3) ∧
  (∀ e i,
    let x₁ := PWRecStep h e
    let x₂ := PWRecStep x₁ (row e).1
    let x₃ := PWRecStep x₂ (row e).2.1
    let x₄ := PWRecStep x₃ (row e).2.2.1
    let x₅ := PWRecStep x₄ (row e).2.2.2
    h i ≤ 5 ∧ x₁ i ≤ 7 ∧ x₂ i ≤ 7 ∧ x₃ i ≤ 7 ∧ x₄ i ≤ 7 ∧ x₅ i ≤ 7 ∧
    x₅ i ≤ h (if e.val < 4 then PWAt 7 (25 - i.val) else i)) ∧
  (∀ e, e ∈ PWAuth (PWOutside 7 2) 1 ↔ e = 9) ∧
  row 9 = (4, 3, 2, 1) ∧
  let pair (x : PWRecState) := (x 8, x 9)
  let y₁ := PWRecStep h 9
  let y₂ := PWRecStep y₁ 4
  let y₃ := PWRecStep y₂ 3
  let y₄ := PWRecStep y₃ 2
  let y₅ := PWRecStep y₄ 1
  [pair h, pair y₁, pair y₂, pair y₃, pair y₄, pair y₅] =
    [(3, 5), (5, 7), (7, 4), (4, 6), (6, 3), (3, 5)]

end ProtectiveWithdrawal.Cards
