module

public import ProtectiveWithdrawal.Cards.Solutions.S_coherence_v1
public import ProtectiveWithdrawal.Cards.Closed.C_cut_window

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_coherence : T_coherence := S_coherence_v1 C_cut_window

end ProtectiveWithdrawal.Cards
