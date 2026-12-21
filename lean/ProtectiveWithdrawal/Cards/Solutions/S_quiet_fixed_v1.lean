module

public import ProtectiveWithdrawal.Cards.Theorems.T_quiet_fixed
public import ProtectiveWithdrawal.Cards.Theorems.T_quiet_boxes

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem S_quiet_fixed_v1 (h : T_quiet_boxes) : T_quiet_fixed := by
  intro x
  exact (h x).1.trans (h x).2.symm

end ProtectiveWithdrawal.Cards
