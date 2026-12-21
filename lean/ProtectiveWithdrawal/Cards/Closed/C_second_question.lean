module

public import ProtectiveWithdrawal.Cards.Solutions.S_second_question_v1
public import ProtectiveWithdrawal.Cards.Closed.C_day_sum
public import ProtectiveWithdrawal.Cards.Closed.C_shift_freq

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem C_second_question : T_second_question := S_second_question_v1 C_day_sum C_shift_freq

end ProtectiveWithdrawal.Cards
