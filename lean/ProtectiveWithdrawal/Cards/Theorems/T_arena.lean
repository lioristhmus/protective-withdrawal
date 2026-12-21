module

public import ProtectiveWithdrawal.Cards.Definitions.D_arena_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- In Appendix A.3 a winning family for the capacity-six game gives
a packed family closed under the two symmetries, with a quiet move and
a response to holder four from the continuations selected at zero. -/
def T_arena : Prop :=
  (∃ W, PWRecGame W) → ∃ V, PWArena V

end ProtectiveWithdrawal.Cards
