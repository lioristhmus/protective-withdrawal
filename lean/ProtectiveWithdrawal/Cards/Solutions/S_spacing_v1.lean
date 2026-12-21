module

public import ProtectiveWithdrawal.Cards.Theorems.T_spacing
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- The shifted reference dates lie in [0,t+d) and meet each bin at most once.
private lemma countDates (P : ℕ → Prop) [DecidablePred P] (c : ℕ → ℕ) (L d : ℕ)
    (hc : ∀ s, P s → c s ≤ s ∧ s ≤ c s + d)
    (gap : ∀ s t, s < t → P s → P t → c s + L ≤ c t)
    (a t m : ℕ) (bound : t + d ≤ m * L) :
    (∑ s ∈ Finset.Ico a (a + t), if P s then 1 else 0) ≤ m := by
  by_cases hz : L = 0
  · rw [hz, Nat.mul_zero] at bound
    have ht : t = 0 := by omega
    simp [ht]
  have hL : 0 < L := by omega
  let A := (Finset.Ico a (a + t)).filter P
  let f (s : ℕ) := (c s + d - a) / L
  have inc (s u : ℕ) (hs : s ∈ A) (hu : u ∈ A) (lt : s < u) : f s < f u := by
    obtain ⟨hs', ps⟩ := Finset.mem_filter.mp hs
    have lo := (Finset.mem_Ico.mp hs').1
    have hi := (hc s ps).2
    have sep := gap s u lt ps (Finset.mem_filter.mp hu).2
    have lower := Nat.div_mul_le_self (c s + d - a) L
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le hL).mpr
    rw [Nat.succ_mul]
    unfold f
    omega
  rw [Finset.sum_boole, Nat.cast_id]
  change A.card ≤ m
  calc
    _ ≤ (Finset.range m).card := by
      apply Finset.card_le_card_of_injOn f
      · intro s hs
        obtain ⟨hs', ps⟩ := Finset.mem_filter.mp hs
        have lo := (Finset.mem_Ico.mp hs').1
        have hi := (Finset.mem_Ico.mp hs').2
        have le := (hc s ps).1
        apply Finset.mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul hL).mpr
        omega
      · intro s hs u hu eq
        rcases lt_trichotomy s u with lt | rfl | gt
        · exact ((inc s u hs hu lt).ne eq).elim
        · rfl
        · exact ((inc u s hu hs gt).ne eq.symm).elim
    _ = m := Finset.card_range m

/-- Apply the date count to nonempty refusals after summing over owners. -/
theorem S_spacing_v1 : T_spacing := by
  refine ⟨countDates, ?_⟩
  intro k L m _ r hr j T
  have h := countDates (fun s => r s ≠ none) id L 0
    (fun s _ => ⟨le_rfl, le_rfl⟩) hr.2 (j * T) T (2 * m)
    (by dsimp [T]; rw [Nat.mul_right_comm 2 L m])
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro u _
  cases he : r (j * T + u) with
  | none => simp [PWReturned, he]
  | some i => simp [PWReturned, he]

end ProtectiveWithdrawal.Cards
