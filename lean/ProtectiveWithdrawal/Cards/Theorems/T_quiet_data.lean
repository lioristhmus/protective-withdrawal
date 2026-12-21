module

public import ProtectiveWithdrawal.Cards.Definitions.D_quiet_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_box_count_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- For the sorted quiet corners of Appendix A.3, a diagram of depth
fifteen passes the box checker with the stated count for the quiet set. -/
def T_quiet_data : Prop :=
  ∃ g : List (List (List ℕ)), g.length = 15 ∧
    PWBoxCheck PWQuietBoxes.mergeSort g 1918868854 = true

end ProtectiveWithdrawal.Cards
