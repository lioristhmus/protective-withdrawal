module

public import ProtectiveWithdrawal.Cards.Theorems.T_real_frequency
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma breakEstimate (R : ℝ) (e : ℕ → PWReader 7) (X : ℕ → PWReader 7 → ℝ)
    (i : PWReader 7) (start : 0 ≤ X 0 i) (T : ℕ)
    (step : ∀ t < T, ∀ j, X (t + 1) j =
      if PWDist (e t) j % 2 = 1 then max 0 (X t j - R) else X t j + 7) :
    7 * (T : ℝ) ≤ (7 + R) *
      ((∑ t ∈ Finset.range T, if PWDist (e t) i % 2 = 1 then 1 else 0 : ℕ) : ℝ) + X T i := by
  induction T with
  | zero => simpa using start
  | succ T ih =>
    have h := ih (fun t ht => step t (Nat.lt_succ_of_lt ht))
    rw [Finset.sum_range_succ, step T (Nat.lt_succ_self _) i]
    by_cases hp : PWDist (e T) i % 2 = 1
    · simp only [hp, ite_true, Nat.cast_add, Nat.cast_one]
      linarith only [h, le_max_right (0 : ℝ) (X T i - R)]
    · simp only [hp, ite_false, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith only [h]

private lemma edgeCountNine (e : ℕ → PWReader 7) (T : ℕ) :
    (∑ t ∈ Finset.range T, if e t = 9 then 1 else 0) +
    (∑ t ∈ Finset.range T, if PWDist (e t) 8 % 2 = 1 then 1 else 0) +
    (∑ t ∈ Finset.range T, if PWDist (e t) 9 % 2 = 1 then 1 else 0) = T := by
  have edgeDay : ∀ f : PWReader 7,
      (if f = 9 then 1 else 0) + (if PWDist f 8 % 2 = 1 then 1 else 0) +
      (if PWDist f 9 % 2 = 1 then 1 else 0) = (1 : ℕ) := by decide
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have := edgeDay (e T)
    omega

private lemma phaseCount (e : ℕ → PWReader 7) (s T : ℕ)
    (honor : ∀ t < T, (s + t) % 5 = 0 → e t ∈ PWAuth (PWOutside 7 2) 1) :
    T + (s + 4) % 5 ≤
      5 * (∑ t ∈ Finset.range T, if e t = 9 then 1 else 0) + (s + T + 4) % 5 := by
  have unique : ∀ f : PWReader 7, f ∈ PWAuth (PWOutside 7 2) 1 → f = 9 := by
    simp only [PWAuth, PWOutside, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  induction T with
  | zero => simp
  | succ T ih =>
    have h := ih (fun t ht => honor t (Nat.lt_succ_of_lt ht))
    rw [Finset.sum_range_succ]
    by_cases hp : (s + T) % 5 = 0
    · rw [ite_eq_left (unique _ (honor T (Nat.lt_succ_self _) hp))]
      omega
    · omega

/-- Sum the nominal increments, using reflection only as a lower bound.
Count the two endpoints and holder of the edge round by round, and
track the phase of the periodic requests to handle incomplete blocks. -/
theorem S_real_frequency_v1 : T_real_frequency := by
  intro R B e X T start step bound
  let b (i : PWReader 7) : ℕ := ∑ t ∈ Finset.range T, if PWDist (e t) i % 2 = 1 then 1 else 0
  let N : ℕ := ∑ t ∈ Finset.range T, if e t = 9 then 1 else 0
  have hb (i : PWReader 7) : 7 * (T : ℝ) ≤ (7 + R) * b i + B :=
    (breakEstimate R e X i (start i) T step).trans (add_le_add le_rfl (bound i))
  have edge : N + b 8 + b 9 = T := edgeCountNine e T
  refine ⟨hb, edge, ?_, fun s => phaseCount e s T⟩
  have count : (N : ℝ) + b 8 + b 9 = T := by exact_mod_cast edge
  change (7 + R) * N ≤ (R - 7) * T + 2 * B
  linarith only [hb 8, hb 9, congrArg (fun x : ℝ => (7 + R) * x) count]

end ProtectiveWithdrawal.Cards
