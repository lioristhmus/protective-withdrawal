module

public import ProtectiveWithdrawal.Cards.Theorems.T_both_rules

@[expose] public section

namespace ProtectiveWithdrawal.Cards

theorem S_both_rules_v1 : T_both_rules := by
  unfold T_both_rules
  intro U V Z eligible
  have unique : ∀ e : Fin 15, eligible e ↔ e = 9 := by
    unfold eligible U V Z
    decide
  refine ⟨unique, ?_⟩
  intro holder X requests initial update
  have safe : ∀ e : Fin 15, Z e 8 = false ∨ Z e 9 = false := by
    unfold Z
    decide
  have ordinary (t : Nat) :
      X t 8 + X t 9 ≤ X (t + 1) 8 + X (t + 1) 9 + 1 := by
    rw [update t 8, update t 9]
    obtain h | h := safe (holder t)
    · rw [h]
      cases Z (holder t) 9 <;> simp <;> omega
    · rw [h]
      cases Z (holder t) 8 <;> simp <;> omega
  have forced (j : Nat) :
      X (5 * j + 1) 8 + X (5 * j + 1) 9 = X (5 * j) 8 + X (5 * j) 9 + 14 := by
    rw [update _ 8, update _ 9, (unique _).mp (requests j)]
    change X (5 * j) 8 + 7 + (X (5 * j) 9 + 7) = _
    omega
  have growth (j : Nat) : 10 * j ≤ X (5 * j) 8 + X (5 * j) 9 := by
    induction j with
    | zero => simp [initial]
    | succ j ih =>
      have h₀ := forced j
      have h₁ := ordinary (5 * j + 1)
      have h₂ := ordinary (5 * j + 1 + 1)
      have h₃ := ordinary (5 * j + 1 + 1 + 1)
      have h₄ := ordinary (5 * j + 1 + 1 + 1 + 1)
      change 10 * j + 10 ≤ X (5 * j + 1 + 1 + 1 + 1 + 1) 8 + X (5 * j + 1 + 1 + 1 + 1 + 1) 9
      omega
  refine ⟨growth, ?_⟩
  intro B
  refine ⟨5 * (B + 1), ?_⟩
  have h := growth (B + 1)
  omega

end ProtectiveWithdrawal.Cards
