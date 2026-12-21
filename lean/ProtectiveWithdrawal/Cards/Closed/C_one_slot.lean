module

public import ProtectiveWithdrawal.Cards.Solutions.S_one_slot_v1
public import ProtectiveWithdrawal.Cards.Closed.C_shift_freq

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_one_slot : T_one_slot := S_one_slot_v1 C_shift_freq

end ProtectiveWithdrawal.Cards
