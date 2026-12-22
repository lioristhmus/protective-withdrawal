module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Figure 3, with A, B and C at positions 0, 2 and 4. On the low date
A takes B's check. On the double date B takes A's check. All three panels
fill exactly two slots per worker when each own-check slot is available. -/
def T_handover_example : Prop :=
  let row := fun (a b c : ℕ) (i : PWReader 2) =>
    if i.val = 0 then a else if i.val = 2 then b else if i.val = 4 then c else 0
  let route := fun (a b : ℕ) (i j : PWReader 2) => if i.val = a ∧ j.val = b then 1 else 0
  let ordinary : PWDay 2 := (0, row 1 1 1, row 1 1 1, row 0 0 0, row 0 0 0)
  let low : PWDay 2 := (0, row 0 1 1, row 0 1 1, row 0 0 0, row 0 1 0)
  let double : PWDay 2 := (0, row 2 0 1, row 0 0 1, row 0 0 0, row 1 0 0)
  let shown := fun (q : ℕ) (d : PWDay 2) (h : PWReader 2 → PWReader 2 → ℕ) =>
    PWDayOK 2 q d ∧ (∀ i, h i i = 0) ∧
      (∀ i, (∑ j, h i j) = d.give i + d.back i) ∧
      (∀ j, d.first j + d.own j + 2 * (∑ i, h i j) = if j ∈ PWActive d.holder then 2 else 0)
  shown 3 ordinary (fun _ _ => 0) ∧ shown 2 low (route 2 0) ∧ shown 3 double (route 0 2) ∧
    (∑ i, low.first i) + (∑ i, double.first i) = 5

end ProtectiveWithdrawal.Cards
