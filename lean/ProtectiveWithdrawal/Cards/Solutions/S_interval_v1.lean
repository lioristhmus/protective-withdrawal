module

public import ProtectiveWithdrawal.Cards.Theorems.T_interval

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Extend all previous suffixes by one round. If the new load vanishes,
use the empty suffix. Otherwise the old maximizing suffix still attains equality. -/
theorem S_interval_v1 : T_interval := by
  unfold T_interval
  intro k n rest X initial step breaks T
  have empty (t : ℕ) : breaks t t = 0 := by simp [breaks]
  induction T with
  | zero =>
    constructor
    · intro s _
      simp
    · exact ⟨0, le_rfl, by simp [initial, empty]⟩
  | succ t ih =>
    have extend (s : ℕ) (hs : s ≤ t) :
        k * (t + 1 - s) = k * (t - s) + k ∧
        n * breaks s (t + 1) = n * breaks s t + (if rest t then n else 0) := by
      dsimp only [breaks]
      rw [show t + 1 - s = t - s + 1 by omega, Nat.mul_succ,
        Finset.sum_range_succ, Nat.add_sub_of_le hs, Nat.mul_add]
      cases rest t <;> simp
    have update := step t
    constructor
    · intro s hs
      by_cases h : s ≤ t
      · obtain ⟨a, b⟩ := extend s h
        have bound := ih.1 s h
        omega
      · rw [show s = t + 1 by omega]
        simp
    · by_cases hz : X (t + 1) = 0
      · exact ⟨t + 1, le_rfl, by simp [hz, empty]⟩
      · obtain ⟨s, hs, eq⟩ := ih.2
        obtain ⟨a, b⟩ := extend s hs
        exact ⟨s, by omega, by omega⟩

end ProtectiveWithdrawal.Cards
