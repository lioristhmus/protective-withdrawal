module

public import ProtectiveWithdrawal.Cards.Theorems.T_general_deadline
public import ProtectiveWithdrawal.Cards.Theorems.T_uniform_blocks

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Apply the uniform construction to a witness of roster feasibility. -/
theorem S_general_deadline_v1 (blocks : T_uniform_blocks) : T_general_deadline := by
  intro k g L A B rate hk hg hL hcase ha feasible h0 hrate
  obtain ⟨m, hm, hd, _, sched⟩ := blocks k L B hk hL hcase
  obtain ⟨w, causal, legal⟩ := feasible
  obtain ⟨p, hp, both⟩ := sched g A rate w hg ha causal legal h0 hrate
  exact ⟨m, hm, hd, p, hp, fun a r h₁ h₂ ho => (both a r h₁ h₂ ho).2⟩

end ProtectiveWithdrawal.Cards
