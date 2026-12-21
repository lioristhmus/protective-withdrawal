module

public import ProtectiveWithdrawal.Cards.Theorems.T_periodic_count
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Sum over A, retaining just the first allowance of each period.
A shortfall in the count would increase the total load every period. -/
theorem S_periodic_count_v1 : T_periodic_count := by
  unfold T_periodic_count
  intro H inst k g A holder L B hg hstep hbound hperiod
  let S (t : ℕ) := ∑ e ∈ A, L e t
  let Q (t : ℕ) (e : H) := (2 * k + 1) * (if holder t = e then 1 else 0)
  have hday (t : ℕ) : S t + (∑ e ∈ A, Q t e) ≤ S (t + 1) + A.card := by
    have h : (∑ e ∈ A, (L e t + Q t e)) ≤ ∑ e ∈ A, (L e (t + 1) + 1) :=
      Finset.sum_le_sum fun e he => hstep e he t
    simpa only [S, Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul,
      Nat.mul_one] using h
  have hspan (t d : ℕ) (hd : 0 < d) :
      S t + (∑ e ∈ A, Q t e) ≤ S (t + d) + d * A.card := by
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases h : d = 0
      · subst d
        simpa using hday t
      · have hprev := ih (by omega)
        have hnext := hday (t + d)
        rw [Nat.succ_mul, Nat.add_succ, Nat.succ_eq_add_one (t + d)]
        omega
  by_contra hsmall
  have hgrowth (j : ℕ) : j ≤ S (g * j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hq : Q (g * j) (holder (g * j)) ≤ ∑ e ∈ A, Q (g * j) e :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hperiod j)
      have hcharge : Q (g * j) (holder (g * j)) = 2 * k + 1 := by simp [Q]
      have hblock := hspan (g * j) g hg
      rw [Nat.mul_succ]
      omega
  have hcap (t : ℕ) : S t ≤ A.card * B := by
    have h : (∑ e ∈ A, L e t) ≤ ∑ _e ∈ A, B :=
      Finset.sum_le_sum fun e he => hbound e he t
    simpa only [S, Finset.sum_const, Nat.nsmul_eq_mul] using h
  exact Nat.not_succ_le_self _ ((hgrowth (A.card * B + 1)).trans (hcap _))

end ProtectiveWithdrawal.Cards
