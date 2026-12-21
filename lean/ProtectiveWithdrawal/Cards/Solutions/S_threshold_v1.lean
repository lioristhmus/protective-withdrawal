module

public import ProtectiveWithdrawal.Cards.Theorems.T_threshold
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Reader 1 forces holder 9 every fifth round. The combined load of
8 and 9 gains at least 42 - 4R per block, which cannot be positive. -/
theorem S_threshold_v1 : T_threshold := by
  unfold T_threshold
  rintro R B hR ⟨policy, _, hall⟩
  let a : PWStream 7 := fun t => if t % 5 = 0 then some 1 else none
  have mult (t : ℕ) (ht : a t ≠ none) : t % 5 = 0 := by
    by_contra h
    exact ht (ite_eq_right h)
  have legal : PWLegal 5 Finset.univ a := by
    refine ⟨fun _ _ _ => Finset.mem_univ _, ?_⟩
    intro s t hst hs ht
    have := mult s hs
    have := mult t ht
    omega
  obtain ⟨honor, X, initial, update, bound⟩ := hall a legal
  have unique : ∀ e : PWReader 7, e ∈ PWAuth (PWOutside 7 2) 1 → e = 9 := by
    simp only [PWAuth, PWOutside, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have safe : ∀ e : PWReader 7, PWDist e 8 % 2 ≠ 1 ∨ PWDist e 9 % 2 ≠ 1 := by
    decide
  let L := fun t => X t 8 + X t 9
  have ordinary (t : ℕ) : L t + 7 - R ≤ L (t + 1) := by
    unfold L
    rw [update t 8, update t 9]
    obtain h | h := safe (policy a t)
    · rw [ite_eq_right h]
      split
      · linarith only [le_max_right (0 : ℝ) (X t 9 - R)]
      · linarith only [hR]
    · rw [ite_eq_right h]
      split
      · linarith only [le_max_right (0 : ℝ) (X t 8 - R)]
      · linarith only [hR]
  have forced (j : ℕ) : L (5 * j + 1) = L (5 * j) + 14 := by
    have he := unique _ (honor (5 * j) 1 (by simp [a]))
    unfold L
    rw [update _ 8, update _ 9, he]
    change X (5 * j) 8 + 7 + (X (5 * j) 9 + 7) = _
    linarith
  have growth (j : ℕ) : (j : ℝ) * (42 - 4 * R) ≤ L (5 * j) := by
    induction j with
    | zero => simp [L, initial]
    | succ j ih =>
      rw [Nat.mul_succ, Nat.cast_succ]
      linarith only [ih, forced j, ordinary (5 * j + 1), ordinary (5 * j + 2),
        ordinary (5 * j + 3), ordinary (5 * j + 4)]
  by_contra h
  have pos : 0 < 42 - 4 * R := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt ((B + B) / (42 - 4 * R))
  exact (not_lt_of_ge ((growth j).trans (add_le_add (bound _ 8) (bound _ 9))))
    ((div_lt_iff₀ pos).mp hj)

end ProtectiveWithdrawal.Cards
