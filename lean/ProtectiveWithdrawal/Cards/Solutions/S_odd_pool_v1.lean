module

public import ProtectiveWithdrawal.Cards.Theorems.T_odd_pool
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k r : ℕ}

private def countAt (S : Finset (PWReader k)) (t : ℕ) :=
  (PWAuth S (PWAt k t)).card

private lemma turnAt (k t : ℕ) : PWAt k (t + (2 * k + 1)) = PWAt k t :=
  Fin.ext (Nat.add_mod_right _ _)

private lemma atVal (i : PWReader k) : PWAt k i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

-- The clockwise step increases all distances by one, with a single reset.
private lemma distances (hk : 1 ≤ k) (t : ℕ) (e : PWReader k) :
    (e = PWAt k (t + 1) ∧ PWDist e (PWAt k t) = 2 * k ∧ PWDist e (PWAt k (t + 1)) = 0) ∨
    (e ≠ PWAt k (t + 1) ∧ PWDist e (PWAt k (t + 1)) = PWDist e (PWAt k t) + 1) := by
  have hs : (PWAt k (t + 1)).val = (PWAt k t).val + 1 ∨
      ((PWAt k t).val = 2 * k ∧ (PWAt k (t + 1)).val = 0) := by
    dsimp only [PWAt]
    rw [Nat.add_mod t 1, Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega)]
    by_cases h : t % (2 * k + 1) = 2 * k
    · right
      exact ⟨h, by rw [h, Nat.mod_self]⟩
    · left
      have := Nat.mod_lt t (show 0 < 2 * k + 1 by omega)
      exact Nat.mod_eq_of_lt (by omega)
  by_cases he : e = PWAt k (t + 1)
  · left
    refine ⟨he, ?_⟩
    subst e
    unfold PWDist
    split_ifs <;> omega
  · right
    refine ⟨he, ?_⟩
    have hne : e.val ≠ (PWAt k (t + 1)).val := fun h => he (Fin.ext h)
    unfold PWDist
    split_ifs <;> omega

-- The authorized sets of consecutive readers partition the pool
-- after removing the second reader.
private lemma adjacent (hk : 1 ≤ k) (S : Finset (PWReader k)) (t : ℕ) :
    countAt S t + countAt S (t + 1) + (if PWAt k (t + 1) ∈ S then 1 else 0) = S.card := by
  have hd : Disjoint (PWAuth S (PWAt k t)) (PWAuth S (PWAt k (t + 1))) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    have h := (Finset.mem_filter.mp he).2
    have h' := (Finset.mem_filter.mp he').2
    rcases distances hk t e with ⟨_, ha, hb⟩ | ⟨_, hab⟩ <;> omega
  have hu : PWAuth S (PWAt k t) ∪ PWAuth S (PWAt k (t + 1)) =
      S.erase (PWAt k (t + 1)) := by
    apply Finset.ext
    intro e
    rw [Finset.mem_union, PWAuth, PWAuth, Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
    by_cases h : e ∈ S
    · simp only [h, true_and, and_true]
      rcases distances hk t e with ⟨he, ha, hb⟩ | ⟨he, hab⟩
      · exact iff_of_false (by omega) (fun hne => hne he)
      · exact iff_of_true (by omega) he
    · simp [h]
  unfold countAt
  rw [← Finset.card_union_of_disjoint hd, hu]
  by_cases h : PWAt k (t + 1) ∈ S
  · rw [ite_eq_left h, Finset.card_erase_of_mem h]
    have := Finset.card_pos.mpr ⟨_, h⟩
    omega
  · rw [ite_eq_right h, Finset.erase_eq_of_notMem h, Nat.add_zero]

private lemma atMember (hk : 1 ≤ k) {S : Finset (PWReader k)}
    (h : PWPoolCount r S) (t : ℕ) (ht : PWAt k t ∈ S) :
    r + countAt S t + 1 ≤ S.card := by
  have hstep := adjacent hk S (t + 2 * k)
  have hturn : countAt S (t + (2 * k + 1)) = countAt S t := by
    unfold countAt
    rw [turnAt]
  rw [Nat.add_assoc t (2 * k) 1, hturn, turnAt, ite_eq_left ht] at hstep
  have hle : r ≤ countAt S (t + 2 * k) := h _
  omega

private lemma gapsNecessary (hk : 1 ≤ k) {S : Finset (PWReader k)}
    (hs : S.card = 2 * r + 1) (h : PWPoolCount r S) : PWOddGaps S := by
  intro t d hd _ ht hend hskip
  have alt (m : ℕ) (hm : m < d) : countAt S (t + m) = r + m % 2 := by
    induction m with
    | zero =>
      have := atMember hk h t ht
      have lower : r ≤ countAt S t := h _
      rw [Nat.add_zero]
      omega
    | succ m ih =>
      have hstep := adjacent hk S (t + m)
      rw [Nat.add_assoc t m 1, ite_eq_right (hskip (m + 1) (by omega) hm)] at hstep
      have := ih (by omega)
      omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hstep := adjacent hk S (t + m)
  rw [Nat.add_assoc t m 1, ite_eq_left hend] at hstep
  have := alt m (by omega)
  have lower : r ≤ countAt S (t + (m + 1)) := h _
  omega

-- Starting at a selected point, the predicted count is r plus the
-- parity of the distance d from the most recent selected point.
-- Its difference from the actual count reverses sign at each step.
private lemma propagate (hk : 1 ≤ k) {S : Finset (PWReader k)}
    (hs : S.card = 2 * r + 1) (hg : PWOddGaps S) (t : ℕ) (ht : PWAt k t ∈ S)
    (m : ℕ) (hm : m ≤ 2 * k + 1) :
    ∃ j d : ℕ, j + d = m ∧ PWAt k (t + j) ∈ S ∧
      (∀ l : ℕ, 0 < l → l ≤ d → PWAt k (t + j + l) ∉ S) ∧
      (if m % 2 = 0 then countAt S (t + m) = countAt S t + d % 2
       else countAt S (t + m) + countAt S t = 2 * r + d % 2) := by
  induction m with
  | zero =>
    refine ⟨0, 0, rfl, ht, ?_, ?_⟩
    · intro l hl hl'
      omega
    · simp
  | succ m ih =>
    obtain ⟨j, d, hj, hmem, hskip, hcount⟩ := ih (by omega)
    have hstep := adjacent hk S (t + m)
    rw [Nat.add_assoc t m 1] at hstep
    by_cases hnext : PWAt k (t + (m + 1)) ∈ S
    · have hodd : (d + 1) % 2 = 1 := by
        apply hg (t + j) (d + 1) (by omega) (by omega) hmem
        · rwa [show t + j + (d + 1) = t + (m + 1) by omega]
        · intro l hl hl'
          exact hskip l hl (by omega)
      refine ⟨m + 1, 0, rfl, hnext, ?_, ?_⟩
      · intro l hl hl'
        omega
      · rw [ite_eq_left hnext] at hstep
        split at hcount <;> split <;> omega
    · refine ⟨j, d + 1, by omega, hmem, ?_, ?_⟩
      · intro l hl hl'
        by_cases le : l ≤ d
        · exact hskip l hl le
        · rwa [show t + j + l = t + (m + 1) by omega]
      · rw [ite_eq_right hnext] at hstep
        split at hcount <;> split <;> omega

private lemma gapsSufficient (hk : 1 ≤ k) {S : Finset (PWReader k)}
    (hs : S.card = 2 * r + 1) (hg : PWOddGaps S) : PWPoolCount r S := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have ht : PWAt k e.val ∈ S := by rwa [atVal]
  have hturn : countAt S (e.val + (2 * k + 1)) = countAt S e.val := by
    unfold countAt
    rw [turnAt]
  have start : countAt S e.val = r := by
    obtain ⟨j, d, hj, _, hskip, hcount⟩ := propagate hk hs hg e.val ht (2 * k + 1) le_rfl
    have hd : d = 0 := by
      by_contra hpos
      have hlast := hskip d (by omega) le_rfl
      rw [Nat.add_assoc, hj, turnAt] at hlast
      exact hlast ht
    rw [ite_eq_right (by omega : (2 * k + 1) % 2 ≠ 0)] at hcount
    omega
  intro i
  obtain ⟨m, hm, hi⟩ : ∃ m : ℕ, m ≤ 2 * k + 1 ∧ PWAt k (e.val + m) = i := by
    by_cases hel : e.val ≤ i.val
    · exact ⟨i.val - e.val, by omega, by rw [Nat.add_sub_of_le hel, atVal]⟩
    · refine ⟨i.val + (2 * k + 1) - e.val, by omega, ?_⟩
      rw [Nat.add_sub_of_le (by omega), turnAt, atVal]
  obtain ⟨_, d, _, _, _, hcount⟩ := propagate hk hs hg e.val ht m hm
  rw [← hi]
  change r ≤ countAt S (e.val + m)
  split at hcount <;> omega

/-- Use the adjacent count identity for the lower bound and necessity.
For sufficiency the alternating difference vanishes on an odd cycle. -/
theorem S_odd_pool_v1 : T_odd_pool := by
  unfold T_odd_pool
  intro k r hk hr S
  constructor
  · intro h
    have hle : r ≤ S.card := (h (PWAt k 0)).trans (Finset.card_filter_le _ _)
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have ht : PWAt k e.val ∈ S := by rwa [atVal]
    have := atMember hk h e.val ht
    have lower : r ≤ countAt S e.val := h _
    omega
  · intro hs
    exact ⟨gapsNecessary hk hs, gapsSufficient hk hs⟩

end ProtectiveWithdrawal.Cards
