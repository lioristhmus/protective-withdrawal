module

public import ProtectiveWithdrawal.Cards.Definitions.D_wide_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_masks_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_e_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3, stage ten. At coordinates 11 through 14, each stored parent
block agrees with the five branches from its children, for both the
positive and the reflected negative tables. -/
def T_wide_e : Prop :=
  (PWWideStep false 1848 (PWWidePosMasks 11) PWData10_11.1
      PWData10_12.2.1 PWData10_11.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 11) PWData10_11.1
      PWData10_12.2.2 PWData10_11.2.2) ∧
  (PWWideStep false 1848 (PWWidePosMasks 12) PWData10_12.1
      PWData10_13.2.1 PWData10_12.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 12) PWData10_12.1
      PWData10_13.2.2 PWData10_12.2.2) ∧
  (PWWideStep false 1848 (PWWidePosMasks 13) PWData10_13.1
      PWData10_14.2.1 PWData10_13.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 13) PWData10_13.1
      PWData10_14.2.2 PWData10_13.2.2) ∧
  (PWWideStep false 1848 (PWWidePosMasks 14) PWData10_14.1
      [[1, ((((2^1848-1) <<< 1848) + (2^1848-1)) <<< 36) + 3]] PWData10_14.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 14) PWData10_14.1
      [[((((2^8280-1) <<< 8280) + (2^8280-1)) <<< 36) + 3, 1]] PWData10_14.2.2)

end ProtectiveWithdrawal.Cards
