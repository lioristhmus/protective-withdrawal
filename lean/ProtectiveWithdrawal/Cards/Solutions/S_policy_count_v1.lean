module

public import ProtectiveWithdrawal.Cards.Theorems.T_policy_count
public import ProtectiveWithdrawal.Cards.Theorems.T_cycle_count
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Repeat a single reader's request at all multiples of g. Use a natural
upper bound for the common capacity and apply the periodic count. -/
theorem S_policy_count_v1 (h : T_cycle_count) : T_policy_count := by
  unfold T_policy_count
  intro k g R A hk hg Stream legal dist policy B _causal hall i hi
  let a : Stream := fun t => if g ∣ t then some i else none
  have divides (t : ℕ) (ht : a t ≠ none) : g ∣ t := by
    by_contra hd
    exact ht (by simp [a, hd])
  have hlegal : legal a := by
    constructor
    · intro t u hu
      by_cases hd : g ∣ t
      · simp [a, hd] at hu
        exact hu ▸ hi
      · simp [a, hd] at hu
    · intro s t hst hs ht
      obtain ⟨p, rfl⟩ := divides s hs
      obtain ⟨q, rfl⟩ := divides t ht
      have hpq : p < q :=
        lt_of_not_ge fun hqp => not_le_of_gt hst (Nat.mul_le_mul_left g hqp)
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left g (Nat.succ_le_of_lt hpq)
  obtain ⟨honor, X, _initial, update, bound⟩ := hall a hlegal
  obtain ⟨N, hN⟩ := exists_nat_gt B
  unfold T_cycle_count at h
  refine h k g (A i) (policy a) X N hk hg update ?_ ?_
  · intro t u
    exact Nat.cast_le.mp ((bound t u).trans hN.le)
  · intro j
    exact honor (g * j) i (by simp [a])

end ProtectiveWithdrawal.Cards
