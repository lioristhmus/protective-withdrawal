module

public import ProtectiveWithdrawal.Cards.Solutions.S_even_v1
public import ProtectiveWithdrawal.Cards.Closed.C_best_response

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_even : T_even := S_even_v1 C_best_response

end ProtectiveWithdrawal.Cards
