module

public import ProtectiveWithdrawal.Cards.Definitions.D_wide_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_masks_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_d_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_e_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3, stage ten. At coordinate 10, each stored parent
block agrees with the five branches from its children, for both the
positive and the reflected negative tables. -/
def T_wide_d : Prop :=
  (PWWideStep false 1848 (PWWidePosMasks 10) PWData10_10.1
      PWData10_11.2.1 PWData10_10.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 10) PWData10_10.1
      PWData10_11.2.2 PWData10_10.2.2)

end ProtectiveWithdrawal.Cards
