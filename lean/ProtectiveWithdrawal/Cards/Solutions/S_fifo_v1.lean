module

public import ProtectiveWithdrawal.Cards.Theorems.T_fifo
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma prefix_mono (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    PWSum f a ≤ PWSum f b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- Locate a number in a finite prefix. Comparing its date with each
cut gives the two timing bounds. Conversely, the first number missing
at a cut would contradict the matching on one side or the other. -/
theorem S_fifo_v1 : T_fifo := by
  unfold T_fifo
  intro onDay fifo
  have locate (f : ℕ → ℕ) (b j : ℕ) (hj : j < PWSum f b) :
      ∃ t, t < b ∧ onDay f t j := by
    induction b with
    | zero => simp [PWSum] at hj
    | succ b ih =>
      by_cases h : j < PWSum f b
      · obtain ⟨t, ht, hday⟩ := ih h
        exact ⟨t, Nat.lt_succ_of_lt ht, hday⟩
      · exact ⟨b, Nat.lt_succ_self b, le_of_not_gt h, hj⟩
  have before {f : ℕ → ℕ} {t j : ℕ} (h : onDay f t j) (b : ℕ) :
      j < PWSum f b ↔ t < b := by
    constructor
    · intro hj
      exact lt_of_not_ge fun hbt => (not_lt_of_ge ((prefix_mono f hbt).trans h.1)) hj
    · intro ht
      exact lt_of_lt_of_le h.2 (prefix_mono f ht)
  have uniqueDay {f : ℕ → ℕ} {t u j : ℕ} (ht : onDay f t j) (hu : onDay f u j) :
      t = u := by
    exact Nat.le_antisymm (Nat.le_of_lt_succ ((before ht (u + 1)).mp hu.2))
      (Nat.le_of_lt_succ ((before hu (t + 1)).mp ht.2))
  have queue (D : ℕ) (A S : ℕ → ℕ) : PWExact D A S ↔ fifo D A S := by
    constructor
    · intro h
      constructor
      · intro t j ha
        obtain ⟨u, hu, hs⟩ := locate S (t + 1 + D) j (lt_of_lt_of_le ha.2 (h.2 (t + 1)))
        have ht := (before ha u).mp (lt_of_lt_of_le hs.2 (h.1 u))
        refine ⟨u, ⟨ht, by omega, hs⟩, ?_⟩
        intro v hv
        exact uniqueDay hv.2.2 hs
      · intro u j hs
        obtain ⟨t, ht, ha⟩ := locate A u j (lt_of_lt_of_le hs.2 (h.1 u))
        have hu := (before hs (t + 1 + D)).mp (lt_of_lt_of_le ha.2 (h.2 (t + 1)))
        refine ⟨t, ⟨ht, by omega, ha⟩, ?_⟩
        intro v hv
        exact uniqueDay hv.2.2 ha
    · intro h
      constructor
      · intro b
        apply le_of_not_gt
        intro hj
        obtain ⟨u, hu, hs⟩ := locate S (b + 1) (PWSum A b) hj
        obtain ⟨t, ht, _, ha⟩ := (h.2 u _ hs).exists
        exact (lt_irrefl _) ((before ha b).mpr (by omega))
      · intro b
        apply le_of_not_gt
        intro hj
        obtain ⟨t, ht, ha⟩ := locate A b (PWSum S (b + D)) hj
        obtain ⟨u, _, hu, hs⟩ := (h.1 t _ ha).exists
        exact (lt_irrefl _) ((before hs (b + D)).mpr (by omega))
  refine ⟨queue, ?_⟩
  intro k c g D mode A B rate p
  have same : PWExact D = fifo D := funext fun f => funext fun s => propext (queue D f s)
  rw [same]

end ProtectiveWithdrawal.Cards
