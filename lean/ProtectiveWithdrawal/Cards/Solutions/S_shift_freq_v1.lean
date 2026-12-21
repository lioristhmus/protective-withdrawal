module

public import ProtectiveWithdrawal.Cards.Theorems.T_shift_freq
public import ProtectiveWithdrawal.Cards.Theorems.T_frequency
public import ProtectiveWithdrawal.Cards.Theorems.T_window_lift
public import ProtectiveWithdrawal.Cards.Theorems.T_eligibility
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k : ℕ}

private lemma shiftSum (e : ℕ → PWReader k) (i : PWReader k) (s t : ℕ) :
    (∑ d ∈ Finset.Ico s (s + t), if i ∈ PWActive (e d) then 1 else 0) =
    ∑ j ∈ Finset.range t, if PWDist (e (s + j)) i % 2 = 1 then 0 else 1 := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [PWActive, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_not]

-- Exact telescoping, including at an arbitrary starting date.
private lemma netChange (e : ℕ → PWReader k) (Y : ℕ → PWReader k → ℕ)
    (step : ∀ t i, Y (t + 1) i +
      (if PWDist (e t) i % 2 = 1 then 2 * k + 1 else 0) = Y t i + k)
    (i : PWReader k) (s t : ℕ) :
    Y s i + (2 * k + 1) * (∑ j ∈ Finset.range t,
      if PWDist (e (s + j)) i % 2 = 1 then 0 else 1) =
    Y (s + t) i + (k + 1) * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := step (s + t) i
    rw [Finset.sum_range_succ, Nat.mul_add, Nat.mul_succ,
      Nat.add_succ s t, Nat.succ_eq_add_one (s + t)]
    split_ifs at h ⊢ <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega

-- Advancing the holder decreases the distance unless it wraps from zero.
private lemma advance (hk : 1 ≤ k) (i : PWReader k) (t : ℕ) :
    (PWDist (PWAt k t) i = 0 ∧ PWDist (PWAt k (t + 1)) i = 2 * k) ∨
    PWDist (PWAt k t) i = PWDist (PWAt k (t + 1)) i + 1 := by
  have hs : (PWAt k (t + 1)).val = (PWAt k t).val + 1 ∨
      ((PWAt k t).val = 2 * k ∧ (PWAt k (t + 1)).val = 0) := by
    dsimp only [PWAt]
    rw [Nat.add_mod t 1, Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega)]
    by_cases h : t % (2 * k + 1) = 2 * k
    · exact Or.inr ⟨h, by rw [h, Nat.mod_self]⟩
    · have := Nat.mod_lt t (show 0 < 2 * k + 1 by omega)
      exact Or.inl (Nat.mod_eq_of_lt (by omega))
  unfold PWDist
  split_ifs <;> omega

private lemma fullWindow (hk : 1 ≤ k) :
    PWWindow 3 (PWAuth (Finset.univ : Finset (PWReader k))) := by
  intro i t
  have hit : ∃ d : ℕ, d < 3 ∧ PWDist (PWAt k (t + d)) i % 2 = 1 := by
    by_cases h : PWDist (PWAt k t) i % 2 = 1
    · exact ⟨0, by decide, h⟩
    by_cases h' : PWDist (PWAt k (t + 1)) i % 2 = 1
    · exact ⟨1, by decide, h'⟩
    refine ⟨2, by decide, ?_⟩
    have h₁ := advance hk i t
    have h₂ := advance hk i (t + 1)
    change PWDist (PWAt k (t + 1 + 1)) i % 2 = 1
    omega
  obtain ⟨d, hd, ho⟩ := hit
  exact ⟨d, hd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩⟩

-- With three readers any nonempty set meets every window of length at least three.
private lemma threeWindow {g : ℕ} (hg : 3 ≤ g)
    (A : PWReader 1 → Finset (PWReader 1))
    (count : ∀ i ∈ Finset.univ, 2 * 1 + 1 ≤ g * (A i).card) :
    PWWindow g A := by
  intro i t
  have pos : 0 < (A i).card := by
    have h := count i (Finset.mem_univ _)
    by_contra hn
    rw [show (A i).card = 0 by omega, Nat.mul_zero] at h
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp pos
  have hit : (t + 0) % 3 = e.val ∨ (t + 1) % 3 = e.val ∨ (t + 2) % 3 = e.val := by
    have : e.val < 3 := e.isLt
    omega
  obtain ⟨d, hd, heq⟩ : ∃ d : ℕ, d < g ∧ PWAt 1 (t + d) = e := by
    rcases hit with h | h | h
    · exact ⟨0, by omega, Fin.ext h⟩
    · exact ⟨1, by omega, Fin.ext h⟩
    · exact ⟨2, by omega, Fin.ext h⟩
  refine ⟨d, hd, ?_⟩
  change PWAt 1 (t + d) ∈ A i
  rwa [heq]

/-- Translate the bounded-path estimates to worker sets. For the causal
rotation telescope the auxiliary loads, retaining the same error on both
sides. The count criterion and minimum capacity bound handle three readers. -/
theorem S_shift_freq_v1 (freq : T_frequency) (lift : T_window_lift)
    (elig : T_eligibility) : T_shift_freq := by
  unfold T_shift_freq
  constructor
  · intro k hk
    obtain ⟨daily, intervals⟩ := freq k hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e
      calc
        (PWActive e).card =
            ∑ i, if PWDist e i % 2 ≠ 1 then 1 else 0 := by
              simp only [PWActive, Finset.sum_boole, Nat.cast_id]
        _ = k + 1 := by simp only [ne_eq, ite_not]; exact daily e
    · intro B e X hx i s t
      dsimp only
      rw [shiftSum]
      have h := intervals e X B hx s t i
      exact ⟨h.1, h.2.1⟩
    · intro g hg A ha hw
      obtain ⟨p, causal, works⟩ := lift k g A hk hg ha hw
      refine ⟨p, causal, ?_⟩
      intro a legal
      obtain ⟨honor, bounded, Y, step, hy⟩ := works a legal
      refine ⟨honor, bounded, ?_⟩
      intro i s t
      dsimp only
      rw [shiftSum]
      have h := netChange (p a) Y step i s t
      have h₁ := hy s i
      have h₂ := hy (s + t) i
      omega
    · exact ⟨fun _ _ he => (Finset.mem_filter.mp he).2, fullWindow hk⟩
  · intro g hg A B ha feasible
    obtain ⟨test, lower, _⟩ := elig 1 g A (by decide) hg ha
    have ex : ∃ C : ℝ, PWFeasible g Finset.univ A C := ⟨B, feasible⟩
    obtain ⟨C, hC, _⟩ := (test Finset.univ).2 ex
    refine ⟨threeWindow hg A ((test Finset.univ).1.mp ex), ?_⟩
    have h : ((5 : ℕ) : ℝ) ≤ B := (lower C hC).trans (hC.2 B feasible)
    rwa [Nat.cast_ofNat] at h

end ProtectiveWithdrawal.Cards
