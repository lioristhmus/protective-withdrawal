module

public import ProtectiveWithdrawal.Cards.Definitions.D_wide_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_masks_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_c_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_d_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3, stage ten. At coordinate 9, each stored parent
block agrees with the five branches from its children, for both the
positive and the reflected negative tables. -/
def T_wide_c : Prop :=
  (PWWideStep false 1848 (PWWidePosMasks 9) PWData10_9.1
      PWData10_10.2.1 PWData10_9.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 9) PWData10_9.1
      PWData10_10.2.2 PWData10_9.2.2)

end ProtectiveWithdrawal.Cards
