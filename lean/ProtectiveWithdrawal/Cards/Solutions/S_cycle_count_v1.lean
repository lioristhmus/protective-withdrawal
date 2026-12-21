module

public import ProtectiveWithdrawal.Cards.Theorems.T_cycle_count
public import ProtectiveWithdrawal.Cards.Theorems.T_periodic_count
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Across (pred e, e), the distances from the holder are consecutive
unless e itself receives the allowance. In that case they are 2k and 0.
Adding the two reflected load updates gives the periodic count estimate. -/
theorem S_cycle_count_v1 (h : T_periodic_count) : T_cycle_count := by
  unfold T_cycle_count
  intro k g A holder X B _hk hg dist update bound period
  let pred (e : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
    ⟨if e.val = 0 then 2 * k else e.val - 1, by split <;> omega⟩
  -- The two potential recovery amounts and the allowance term sum to n.
  have charge (u e : Fin (2 * k + 1)) :
      (if dist u (pred e) % 2 = 1 then 2 * k + 1 else 0) +
      (if dist u e % 2 = 1 then 2 * k + 1 else 0) +
      (2 * k + 1) * (if u = e then 1 else 0) = 2 * k + 1 := by
    by_cases he : u = e
    · subst u
      have hp : dist e (pred e) = 2 * k := by
        dsimp only [dist, pred]
        split_ifs <;> omega
      have hz : dist e e = 0 := by simp [dist]
      split_ifs <;> omega
    · have hn : dist u e = dist u (pred e) + 1 := by
        dsimp only [dist, pred]
        split_ifs <;> omega
      split_ifs <;> omega
  let L (e : Fin (2 * k + 1)) (t : ℕ) := X t (pred e) + X t e
  unfold T_periodic_count at h
  refine h (Fin (2 * k + 1)) k g A holder L (B + B) (by omega) ?_ ?_ period
  · intro e _ t
    dsimp only [L]
    rw [update t (pred e), update t e]
    have hc := charge (holder t) e
    omega
  · intro e _ t
    dsimp only [L]
    have hp := bound t (pred e)
    have he := bound t e
    omega

end ProtectiveWithdrawal.Cards
