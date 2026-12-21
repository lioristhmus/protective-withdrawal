module

public import ProtectiveWithdrawal.Cards.Theorems.T_stage_eleven
public import ProtectiveWithdrawal.Cards.Theorems.T_count_from_corners
public import ProtectiveWithdrawal.Cards.Theorems.T_checked_corners
public import ProtectiveWithdrawal.Cards.Theorems.T_small_boxes

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Apply the corner count at depth eleven. The two box volumes add up
to the size of the entire cube. -/
theorem S_stage_eleven_v1 (count : T_count_from_corners) (corners : T_checked_corners)
    (boxes : T_small_boxes) : T_stage_eleven := by
  unfold T_count_from_corners at count
  unfold T_checked_corners at corners
  unfold T_small_boxes at boxes
  exact count 11 PWPos11.flatten PWNeg11.flatten 128948 corners.1.1 corners.1.2 boxes.1
    ((congrArg (fun n : ℕ => n + 128948) boxes.2).trans (by decide))

end ProtectiveWithdrawal.Cards
