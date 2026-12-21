module

public import ProtectiveWithdrawal.Cards.Solutions.S_shift_freq_v1
public import ProtectiveWithdrawal.Cards.Closed.C_frequency
public import ProtectiveWithdrawal.Cards.Closed.C_window_lift
public import ProtectiveWithdrawal.Cards.Closed.C_eligibility

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_shift_freq : T_shift_freq := S_shift_freq_v1 C_frequency C_window_lift C_eligibility

end ProtectiveWithdrawal.Cards
