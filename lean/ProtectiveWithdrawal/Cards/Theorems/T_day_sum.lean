module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- The daily first readings, checks by the original reader and handovers
at cost c together fit into the two slots of each of the k+1 workers. -/
def T_day_sum : Prop :=
  ∀ (k c q : ℕ) (d : PWDay k), 1 ≤ k → PWDayOK c q d →
    (∑ i, d.first i) + (∑ i, d.own i) + c * ((∑ i, d.give i) + (∑ i, d.back i)) ≤
      2 * (k + 1)

end ProtectiveWithdrawal.Cards
