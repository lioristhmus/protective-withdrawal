module

public import ProtectiveWithdrawal.Cards.Definitions.D_wide_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_masks_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_a_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_b_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3, stage ten. At coordinates 0 through 7, each stored parent
block agrees with the five branches from its children, for both the
positive and the reflected negative tables. -/
def T_wide_a : Prop :=
  (PWWideStep false 1848 (PWWidePosMasks 0) PWData10_0.1
      PWData10_1.2.1 PWData10_0.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 0) PWData10_0.1
      PWData10_1.2.2 PWData10_0.2.2) ∧
  (PWWideStep false 1848 (PWWidePosMasks 1) PWData10_1.1
      PWData10_2.2.1 PWData10_1.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 1) PWData10_1.1
      PWData10_2.2.2 PWData10_1.2.2) ∧
  (PWWideStep false 1848 (PWWidePosMasks 2) PWData10_2.1
      PWData10_3.2.1 PWData10_2.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 2) PWData10_2.1
      PWData10_3.2.2 PWData10_2.2.2) ∧
  (PWWideStep false 1848 (PWWidePosMasks 3) PWData10_3.1
      PWData10_4.2.1 PWData10_3.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 3) PWData10_3.1
      PWData10_4.2.2 PWData10_3.2.2) ∧
  (PWWideStep false 1848 (PWWidePosMasks 4) PWData10_4.1
      PWData10_5.2.1 PWData10_4.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 4) PWData10_4.1
      PWData10_5.2.2 PWData10_4.2.2) ∧
  (PWWideStep false 1848 (PWWidePosMasks 5) PWData10_5.1
      PWData10_6.2.1 PWData10_5.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 5) PWData10_5.1
      PWData10_6.2.2 PWData10_5.2.2) ∧
  (PWWideStep false 1848 (PWWidePosMasks 6) PWData10_6.1
      PWData10_7.2.1 PWData10_6.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 6) PWData10_6.1
      PWData10_7.2.2 PWData10_6.2.2) ∧
  (PWWideStep false 1848 (PWWidePosMasks 7) PWData10_7.1
      PWData10_8.2.1 PWData10_7.2.1 ∧
   PWWideStep true 8280 (PWWideNegMasks 7) PWData10_7.1
      PWData10_8.2.2 PWData10_7.2.2)

end ProtectiveWithdrawal.Cards
