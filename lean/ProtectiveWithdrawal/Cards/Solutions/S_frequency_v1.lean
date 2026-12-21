module

public import ProtectiveWithdrawal.Cards.Theorems.T_frequency
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k : ℕ}

private def shifts (u i : PWReader k) : ℕ := if PWDist u i % 2 = 1 then 0 else 1

private def prev (i : PWReader k) : PWReader k :=
  ⟨if i.val = 0 then 2 * k else i.val - 1, by split <;> omega⟩

-- Across an edge, both endpoints work exactly at the holder.
private lemma edge (u i : PWReader k) :
    shifts u i + shifts u (prev i) = 1 + (if u = i then 1 else 0) := by
  unfold shifts
  by_cases h : u = i
  · subst u
    have hp : PWDist i (prev i) = 2 * k := by
      dsimp only [PWDist, prev]
      split_ifs <;> omega
    have hz : PWDist i i = 0 := by simp [PWDist]
    simp [hz, hp, show (2 * k) % 2 = 0 by omega]
  · have hv : u.val ≠ i.val := fun he => h (Fin.ext he)
    have hn : PWDist u i = PWDist u (prev i) + 1 := by
      dsimp only [PWDist, prev]
      split_ifs <;> omega
    rw [ite_eq_right h, hn]
    split_ifs <;> omega

private lemma daily (u : PWReader k) : (∑ i, shifts u i) = k + 1 := by
  have perm : (∑ i, shifts u (prev i)) = ∑ i, shifts u i := by
    refine Finset.sum_bij (fun i _ => prev i) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · intro i _ j _ hij
      apply Fin.ext
      have h := congrArg Fin.val hij
      dsimp only [prev] at h
      split_ifs at h <;> omega
    · intro i _
      let j : PWReader k := ⟨if i.val = 2 * k then 0 else i.val + 1, by split <;> omega⟩
      refine ⟨j, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      by_cases h : i.val = 2 * k <;> simp [prev, j, h]
  have h : (∑ i, (shifts u i + shifts u (prev i))) =
      ∑ i : PWReader k, (1 + (if u = i then 1 else 0) : ℕ) :=
    Finset.sum_congr rfl fun i _ => edge u i
  rw [Finset.sum_add_distrib, perm, Finset.sum_add_distrib, Finset.sum_ite_eq] at h
  rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Nat.mul_one, ite_eq_left (Finset.mem_univ u)] at h
  omega

-- Reflection can only raise the final load above the unreflected sum.
private lemma unreflected (e : ℕ → PWReader k) (X : ℕ → PWReader k → ℕ) (B : ℝ)
    (hx : PWBoundedLoads e X B) (s t : ℕ) (i : PWReader k) :
    (2 * k + 1) * (∑ j ∈ Finset.range t, shifts (e (s + j)) i) ≤
      (k + 1) * t + X (s + t) i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have step : X (s + t) i + (2 * k + 1) * shifts (e (s + t)) i ≤
        k + 1 + X (s + t + 1) i := by
      rw [hx.2.1]
      unfold shifts
      split_ifs <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega
    rw [Finset.sum_range_succ, Nat.mul_add, Nat.mul_succ, Nat.add_succ s t, Nat.succ_eq_add_one (s + t)]
    omega

-- Use every upper bound except the one for i to bound i from below.
private lemma otherReaders (W : PWReader k → ℕ) (a B : ℝ)
    (total : (∑ i, (W i : ℝ)) = a)
    (upper : ∀ i, ((2 * k + 1 : ℕ) : ℝ) * W i ≤ a + B) (i : PWReader k) :
    a ≤ ((2 * k + 1 : ℕ) : ℝ) * W i + (((2 * k + 1 : ℕ) : ℝ) - 1) * B := by
  let n : ℝ := (2 * k + 1 : ℕ)
  let others := Finset.univ.erase i
  have number : (others.card : ℝ) = n - 1 := by
    unfold others n
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hs : (∑ j ∈ others, n * W j) ≤ ∑ _j ∈ others, (a + B) :=
    Finset.sum_le_sum fun j _ => upper j
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, number] at hs
  have ht : (∑ j ∈ others, (W j : ℝ)) + W i = a :=
    (Finset.sum_erase_add _ (fun j => (W j : ℝ)) (Finset.mem_univ i)).trans total
  change a ≤ n * W i + (n - 1) * B
  linarith only [hs, congrArg (fun x : ℝ => n * x) ht]

/-- Count both endpoints of each edge to obtain the daily total. Apply
the reflected load inequality on the chosen interval and sum over the
other readers. The same edge count on this interval gives the allowance
bounds from the two shift bounds. -/
theorem S_frequency_v1 : T_frequency := by
  unfold T_frequency
  intro k _hk
  refine ⟨daily, ?_⟩
  intro e X B hx s t i n w
  let W (r : PWReader k) := ∑ j ∈ Finset.range t, shifts (e (s + j)) r
  let N : ℕ := ∑ j ∈ Finset.range t, if e (s + j) = i then 1 else 0
  change n * W i ≤ w * t + B ∧ w * t ≤ n * W i + (n - 1) * B ∧
    n * N ≤ t + 2 * B ∧ (t : ℝ) ≤ n * N + 2 * (n - 1) * B
  have total : (∑ r, (W r : ℝ)) = w * t := by
    have h : (∑ r, W r) = (k + 1) * t := by
      unfold W
      rw [Finset.sum_comm]
      simp only [daily, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, Nat.mul_comm]
    rw [← Nat.cast_sum, h, Nat.cast_mul]
  have upper (r) : n * W r ≤ w * t + B := by
    have h : (((2 * k + 1) * W r : ℕ) : ℝ) ≤ (((k + 1) * t + X (s + t) r : ℕ) : ℝ) :=
      Nat.cast_le.mpr (unreflected e X B hx s t r)
    rw [Nat.cast_add ((k + 1) * t), Nat.cast_mul (2 * k + 1), Nat.cast_mul (k + 1)] at h
    exact h.trans (add_le_add_right (hx.2.2 (s + t) r) _)
  have lower := otherReaders W (w * t) B total upper
  refine ⟨upper i, lower i, ?_⟩
  have both : W i + W (prev i) = t + N := by
    unfold W
    rw [← Finset.sum_add_distrib]
    simp only [edge, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      Nat.nsmul_eq_mul, Nat.mul_one, N]
  have eq : (W i : ℝ) + W (prev i) = (t : ℝ) + N := by exact_mod_cast both
  have scale := congrArg (fun x : ℝ => n * x) eq
  have ratio : 2 * w = n + 1 := by
    dsimp only [w, n]
    push_cast
    linarith
  have day := congrArg (fun x : ℝ => x * t) ratio
  change ∀ r, w * t ≤ n * W r + (n - 1) * B at lower
  constructor
  · linarith only [day, scale, upper i, upper (prev i)]
  · linarith only [day, scale, lower i, lower (prev i)]

end ProtectiveWithdrawal.Cards
