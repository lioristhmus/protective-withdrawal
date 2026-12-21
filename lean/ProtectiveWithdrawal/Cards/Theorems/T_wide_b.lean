module

public import ProtectiveWithdrawal.Cards.Definitions.D_wide_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_masks_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_b_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_c_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3, stage ten. At coordinate 8, each stored parent
block agrees with the five branches from its children, for both the
positive and the reflected negative tables. -/
def T_wide_b : Prop :=
  (PWWideStep false 1848 (PWWidePosMasks 8) PWData10_8.1
      PWData10_9.2.1 PWData10_8.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 8) PWData10_8.1
      PWData10_9.2.2 PWData10_8.2.2)

end ProtectiveWithdrawal.Cards
