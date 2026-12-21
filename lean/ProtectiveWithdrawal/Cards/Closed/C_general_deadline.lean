module

public import ProtectiveWithdrawal.Cards.Solutions.S_general_deadline_v1
public import ProtectiveWithdrawal.Cards.Closed.C_uniform_blocks

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_general_deadline : T_general_deadline := S_general_deadline_v1 C_uniform_blocks

end ProtectiveWithdrawal.Cards
