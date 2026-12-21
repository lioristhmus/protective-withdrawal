module

public import ProtectiveWithdrawal.Cards.Theorems.T_stage_ten
public import ProtectiveWithdrawal.Cards.Theorems.T_count_from_corners
public import ProtectiveWithdrawal.Cards.Theorems.T_checked_corners
public import ProtectiveWithdrawal.Cards.Theorems.T_wide_boxes

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Apply the corner count at depth ten. The two box volumes add up
to the size of the entire cube. -/
theorem S_stage_ten_v1 (count : T_count_from_corners) (corners : T_checked_corners)
    (boxes : T_wide_boxes) : T_stage_ten := by
  unfold T_count_from_corners at count
  unfold T_checked_corners at corners
  unfold T_wide_boxes at boxes
  exact count 10 PWPos10.flatten PWNeg10.flatten 30181884 corners.2.1 corners.2.2 boxes.1
    ((congrArg (fun n : ℕ => n + 30181884) boxes.2).trans (by decide))

end ProtectiveWithdrawal.Cards
