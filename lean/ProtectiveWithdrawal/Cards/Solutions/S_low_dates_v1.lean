module

public import ProtectiveWithdrawal.Cards.Theorems.T_low_dates
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- Strictly less than one unit is lost to rounding at the left endpoint.
private lemma floorSpan {rate : ℝ} (h0 : 0 ≤ rate) (a d N : ℕ)
    (h : (d : ℝ) * rate + 1 ≤ N) :
    ⌊((a + d : ℕ) : ℝ) * rate⌋₊ < ⌊(a : ℝ) * rate⌋₊ + N := by
  apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) h0)).mpr
  rw [Nat.cast_add, Nat.cast_add]
  linarith only [Nat.lt_floor_add_one ((a : ℝ) * rate), h]

private lemma dayCap {rate : ℝ} (h0 : 0 ≤ rate) (w : ℕ)
    (h : rate ≤ w) (t : ℕ) : PWDemand rate t ≤ w := by
  have bound := floorSpan h0 t 1 (w + 1) (by push_cast; linarith only [h])
  unfold PWDemand
  omega

-- In every d consecutive days there is a low date. Otherwise each
-- first difference would contribute at least k+1 to the telescoping sum.
private lemma lowInSpan {rate : ℝ} (h0 : 0 ≤ rate) (k d : ℕ)
    (h : (d : ℝ) * rate + 1 ≤ ((d * (k + 1) : ℕ) : ℝ)) (a : ℕ) :
    ∃ u < d, PWDemand rate (a + u) ≤ k := by
  by_contra noneLow
  have allHigh (u : ℕ) (hu : u < d) : k < PWDemand rate (a + u) :=
    lt_of_not_ge fun hle => noneLow ⟨u, hu, hle⟩
  have lower (n : ℕ) (hn : n ≤ d) :
      ⌊(a : ℝ) * rate⌋₊ + n * (k + 1) ≤ ⌊((a + n : ℕ) : ℝ) * rate⌋₊ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have start := ih (by omega)
      have step := allHigh n hn
      unfold PWDemand at step
      rw [Nat.succ_mul, ← Nat.add_assoc a n 1]
      omega
  exact (floorSpan h0 a d (d * (k + 1)) h).not_ge (lower d le_rfl)

-- Select one date in each of m adjacent subintervals, keeping local offsets.
private lemma selectDates (rate : ℝ) (k d : ℕ)
    (one : ∀ a : ℕ, ∃ u < d, PWDemand rate (a + u) ≤ k) (a m : ℕ) :
    ∃ low : Finset ℕ, low ⊆ Finset.range (d * m) ∧ low.card = m ∧
      ∀ u ∈ low, PWDemand rate (a + u) ≤ k := by
  induction m with
  | zero => exact ⟨∅, by simp, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨s, sub, size, small⟩ := ih
    obtain ⟨v, hv, low⟩ := one (a + d * m)
    have fresh : d * m + v ∉ s := by
      intro mem
      have := Finset.mem_range.mp (sub mem)
      omega
    rw [Nat.mul_succ]
    refine ⟨insert (d * m + v) s, ?_, by rw [Finset.card_insert_of_notMem fresh, size], ?_⟩
    · intro u hu
      apply Finset.mem_range.mpr
      rcases Finset.mem_insert.mp hu with rfl | mem
      · omega
      · have := Finset.mem_range.mp (sub mem)
        omega
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | mem
      · rw [← Nat.add_assoc]
        exact low
      · exact small u mem

private lemma tenDays (t : ℕ) :
    PWDemand (29 / 10) t = (if t % 10 = 0 then 2 else 3) := by
  have formula (n : ℕ) : ⌊(n : ℝ) * (29 / 10)⌋₊ = n * 29 / 10 := by
    have lo : ((n * 29 / 10 : ℕ) : ℝ) * 10 ≤ (n : ℝ) * 29 := by
      exact_mod_cast (show n * 29 / 10 * 10 ≤ n * 29 by omega)
    have hi : (n : ℝ) * 29 < (((n * 29 / 10 : ℕ) : ℝ) + 1) * 10 := by
      exact_mod_cast (show n * 29 < (n * 29 / 10 + 1) * 10 by omega)
    apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) (by norm_num))).mpr
    constructor
    · linarith only [lo]
    · linarith only [hi]
  unfold PWDemand
  rw [formula, formula]
  have next : (t + 1) * 29 / 10 + t / 10 + 1 = (t + 1) * 3 := by
    have := Nat.mod_lt t (by decide : 0 < 10)
    omega
  split
  · omega
  · have prev : t * 29 / 10 + t / 10 + 1 = t * 3 := by omega
    omega

private lemma rising {rate : ℝ} (h0 : 0 ≤ rate) (t : ℕ) :
    ⌊(t : ℝ) * rate⌋₊ ≤ ⌊((t + 1 : ℕ) : ℝ) * rate⌋₊ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ t)) h0)

/-- Use disjoint intervals of length 2L for the general construction.
For the five-reader calendar use integer division. For three readers
bound the difference of cumulative counts over two consecutive days. -/
theorem S_low_dates_v1 : T_low_dates := by
  refine ⟨?_, tenDays, ?_⟩
  · intro k L m rate _hk hL _hm h0 h T j
    have pos : 0 < 2 * (L : ℝ) := by
      have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
      linarith only [hL']
    have gap : ((2 * L : ℕ) : ℝ) * rate + 1 ≤ ((2 * L * (k + 1) : ℕ) : ℝ) := by
      have scale := mul_le_mul_of_nonneg_left h pos.le
      rw [mul_sub, mul_div_cancel₀ _ pos.ne'] at scale
      push_cast
      linarith only [scale]
    have daily : rate ≤ ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact h.trans (sub_le_self _ (div_nonneg zero_le_one pos.le))
    obtain ⟨s, sub, size, small⟩ :=
      selectDates rate k (2 * L) (lowInSpan h0 k (2 * L) gap) (j * T) m
    refine ⟨s, sub, size, ?_⟩
    intro u _hu
    split
    · exact small u ‹u ∈ s›
    · exact dayCap h0 (k + 1) daily _
  · intro rate h0 h t
    have bound := floorSpan h0 t 2 4 (by push_cast; linarith only [h])
    refine ⟨dayCap h0 2 (by push_cast; linarith only [h]) t, ?_⟩
    rw [show t + 2 = t + 1 + 1 by rfl] at bound
    have left := rising h0 t
    have right := rising h0 (t + 1)
    unfold PWDemand
    omega

end ProtectiveWithdrawal.Cards
