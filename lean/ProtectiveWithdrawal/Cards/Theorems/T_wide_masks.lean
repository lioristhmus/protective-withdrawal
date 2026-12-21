module

public import ProtectiveWithdrawal.Cards.Definitions.D_wide_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_wide_masks_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix A.3, stage 10. The two literal mask tables agree at every
reader and load with the masks of the supplied corner lists. The widths
are the lengths of those lists after flattening their storage blocks. -/
def T_wide_masks : Prop :=
  PWWideMasks PWPos10.flatten PWWidePosMasks ∧
  PWWideMasks PWNeg10.flatten PWWideNegMasks ∧
  PWPos10.flatten.length = 1848 ∧ PWNeg10.flatten.length = 8280

end ProtectiveWithdrawal.Cards
