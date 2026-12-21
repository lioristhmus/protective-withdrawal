module

public import ProtectiveWithdrawal.Cards.Definitions.D_row_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- If the zero state has rank below nineteen and every slot passes the
test with the exact continuation list, the necessary closure conditions
for the game in Appendix A.3 cannot hold for any set of states. -/
def T_barrier : Prop :=
  ∀ (t : PWTable) (ws : List (List ℕ)),
    ws = PWTails → PWEarlier t 19 0 = true →
    (∀ i, i < 16381 → PWRow t ws i = true) →
    ¬ ∃ V, PWArena V

end ProtectiveWithdrawal.Cards
