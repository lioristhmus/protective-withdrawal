module

public import ProtectiveWithdrawal.Cards.Theorems.T_quiet_count
public import ProtectiveWithdrawal.Cards.Theorems.T_quiet_boxes
public import ProtectiveWithdrawal.Cards.Theorems.T_box_count
public import ProtectiveWithdrawal.Cards.Theorems.T_quiet_data
import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma transfer (l : List ℕ) (P : PWRecState → Prop)
    (boxes : ∀ x, P x ↔ ∃ b ∈ l, ∀ i, x i ≤ ((b >>> (5*i.val)) &&& 31))
    (count : T_box_count)
    (data : ∃ g : List (List (List ℕ)), g.length = 15 ∧
      PWBoxCheck l.mergeSort g 1918868854 = true) :
    Nat.card {x : PWRecState // P x} = 1918868854 := by
  obtain ⟨g,hg⟩ := data
  have spec := count l.mergeSort 15 g 1918868854 hg.1
  have card := spec hg.2
  refine Eq.trans ?_ card
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  simp only [List.mem_mergeSort]
  exact boxes x

/-- Sorting preserves membership of the corners, so the certified count
of the box union transfers to the fifth iterate. -/
theorem S_quiet_count_v1 (boxes : T_quiet_boxes) (count : T_box_count)
    (data : T_quiet_data) : T_quiet_count := by
  unfold T_quiet_count
  exact transfer PWQuietBoxes _ (fun x => (boxes x).1) count data

end ProtectiveWithdrawal.Cards
