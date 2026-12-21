module

public import ProtectiveWithdrawal.Cards.Solutions.S_cut_window_v1
public import ProtectiveWithdrawal.Cards.Closed.C_parity_window

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_cut_window : T_cut_window := S_cut_window_v1 C_parity_window

end ProtectiveWithdrawal.Cards
