module

public import ProtectiveWithdrawal.Cards.Theorems.T_wide_boxes
public import ProtectiveWithdrawal.Cards.Theorems.T_wide_count
public import ProtectiveWithdrawal.Cards.Theorems.T_wide_masks
public import ProtectiveWithdrawal.Cards.Theorems.T_wide_a
public import ProtectiveWithdrawal.Cards.Theorems.T_wide_b
public import ProtectiveWithdrawal.Cards.Theorems.T_wide_c
public import ProtectiveWithdrawal.Cards.Theorems.T_wide_d
public import ProtectiveWithdrawal.Cards.Theorems.T_wide_e

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private abbrev Blocks := List (List ℕ)

-- The singleton leaf has both masks full, count one and validity bit one.
-- The last step reads the two leaves in opposite order in the two tables.
private noncomputable def layer (i : ℕ) : Blocks × Blocks × Blocks :=
  [PWData10_0, PWData10_1, PWData10_2, PWData10_3, PWData10_4,
   PWData10_5, PWData10_6, PWData10_7, PWData10_8, PWData10_9,
   PWData10_10, PWData10_11, PWData10_12, PWData10_13, PWData10_14].getD i
    ([],
      [[1, ((((2^1848-1) <<< 1848) + (2^1848-1)) <<< 36) + 3]],
      [[((((2^8280-1) <<< 8280) + (2^8280-1)) <<< 36) + 3, 1]])

private def checked (i : ℕ) : Prop :=
  PWWideStep false 1848 (PWWidePosMasks i) (layer i).1 (layer (i+1)).2.1 (layer i).2.1 ∧
  PWWideStep true 8280 (PWWideNegMasks i) (layer i).1 (layer (i+1)).2.2 (layer i).2.2

private lemma fifteen {P : ℕ → Prop}
    (a : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7)
    (b : P 8) (c : P 9) (d : P 10) (e : P 11 ∧ P 12 ∧ P 13 ∧ P 14) :
    ∀ i < 15, P i := by
  intro i hi
  match i with
  | 0 => exact a.1
  | 1 => exact a.2.1
  | 2 => exact a.2.2.1
  | 3 => exact a.2.2.2.1
  | 4 => exact a.2.2.2.2.1
  | 5 => exact a.2.2.2.2.2.1
  | 6 => exact a.2.2.2.2.2.2.1
  | 7 => exact a.2.2.2.2.2.2.2
  | 8 => exact b
  | 9 => exact c
  | 10 => exact d
  | 11 => exact e.1
  | 12 => exact e.2.1
  | 13 => exact e.2.2.1
  | 14 => exact e.2.2.2
  | n+15 => omega

set_option exponentiation.threshold 8280 in
set_option maxRecDepth 4096 in
/-- Join the audited transitions at all fifteen coordinates. Verify the
leaves and the root in each order, then apply the box counting theorem. -/
theorem S_wide_boxes_v1 (count : T_wide_count) (masks : T_wide_masks)
    (a : T_wide_a) (b : T_wide_b) (c : T_wide_c) (d : T_wide_d) (e : T_wide_e) :
    T_wide_boxes := by
  unfold T_wide_count at count
  unfold T_wide_masks at masks
  have steps := fifteen (P := checked) a b c d e
  constructor
  · refine count PWPos10.flatten 1848 false PWWidePosMasks (fun i => (layer i).1)
      (fun i => (layer i).2.1) 30181884 masks.2.2.1.symm masks.1 ?_
      (fun i hi => (steps i hi).1) ?_
    · unfold PWWideLeaves
      decide +kernel
    · decide +kernel
  · refine count PWNeg10.flatten 8280 true PWWideNegMasks (fun i => (layer i).1)
      (fun i => (layer i).2.2) 30487396241 masks.2.2.2.symm masks.2.1 ?_
      (fun i hi => (steps i hi).2) ?_
    · unfold PWWideLeaves
      decide +kernel
    · decide +kernel

end ProtectiveWithdrawal.Cards
