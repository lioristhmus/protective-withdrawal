module

public import ProtectiveWithdrawal.Cards.Theorems.T_followup
public import ProtectiveWithdrawal.Cards.Theorems.T_rate_need
public import ProtectiveWithdrawal.Cards.Theorems.T_three
public import ProtectiveWithdrawal.Cards.Theorems.T_eligibility
public import ProtectiveWithdrawal.Cards.Theorems.T_general_deadline
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Combine the necessary conditions with the two deadline constructions.
A feasible capacity admits an attained minimum below it, and enlarging a
capacity keeps the same roster and load paths. -/
theorem S_followup_v1 (need : T_rate_need) (three : T_three)
    (eligibility : T_eligibility) (general : T_general_deadline) : T_followup := by
  intro k g A B L rate hk hg hA hL hr possible bound
  have capacity : PWFeasible g Finset.univ A B ↔
      ∃ B₀ : ℝ, B₀ ≤ B ∧ PWMinimum g Finset.univ A B₀ := by
    constructor
    · intro feasible
      obtain ⟨B₀, least, _⟩ :=
        ((eligibility k g A hk hg hA).1 Finset.univ).2 ⟨B, feasible⟩
      exact ⟨B₀, least.2 B feasible, least⟩
    · rintro ⟨B₀, hB, least⟩
      obtain ⟨w, causal, works⟩ := least.1
      refine ⟨w, causal, ?_⟩
      intro a ha
      obtain ⟨honors, X, initial, step, bounded⟩ := works a ha
      exact ⟨honors, X, initial, step, fun t i => (bounded t i).trans hB⟩
  have criterion : possible ↔ PWFeasible g Finset.univ A B ∧ bound := by
    constructor
    · rintro ⟨D, hD, p, hp⟩
      exact need.1 k g A B L rate hk hg hA hL hr D hD p hp
    · rintro ⟨feasible, hbound⟩
      by_cases large : 2 ≤ k ∨ 2 ≤ L
      · obtain ⟨m, _, hD, p, hp, _⟩ :=
          general k g L A B rate hk hg hL large hA feasible hr.1 hbound
        exact ⟨_, hD, p, hp⟩
      · have hk1 : k = 1 := by omega
        have hL1 : L = 1 := by omega
        subst k L
        have threshold : ((1 : ℕ) : ℝ) + 1 - 1 / (2 * ((1 : ℕ) : ℝ)) = 3 / 2 := by
          norm_num
        exact ⟨21, by decide, three g A B rate hg hA feasible hr.1
          (le_trans hbound threshold.le)⟩
  exact ⟨criterion.trans (and_congr capacity Iff.rfl), criterion⟩

end ProtectiveWithdrawal.Cards
