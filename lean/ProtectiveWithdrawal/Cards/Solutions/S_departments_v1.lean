module

public import ProtectiveWithdrawal.Cards.Theorems.T_departments
public import ProtectiveWithdrawal.Cards.Theorems.T_eligibility
public import ProtectiveWithdrawal.Cards.Theorems.T_odd_pool
public import ProtectiveWithdrawal.Cards.Theorems.T_three_residues
public import ProtectiveWithdrawal.Cards.Theorems.T_outside_count

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma authAllowed {k : ℕ} (S : Finset (PWReader k)) : PWAllowable (PWAuth S) :=
  fun _ _ he => (Finset.mem_filter.mp he).2

private lemma fullTurn {k : ℕ} {S : Finset (PWReader k)} (h : PWPoolCount 1 S) :
    PWWindow (2 * k + 1) (PWAuth S) := by
  intro i t
  obtain ⟨e, he⟩ := Finset.card_pos.mp (h i)
  let n := 2 * k + 1
  let d := (e.val + n - t % n) % n
  have ht : t % n < n := Nat.mod_lt _ (Nat.succ_pos _)
  have hd : d < n := Nat.mod_lt _ (Nat.succ_pos _)
  have hit : PWAt k (t + d) = e := by
    apply Fin.ext
    change (t + d) % n = e.val
    rw [Nat.add_mod, Nat.mod_eq_of_lt hd]
    unfold d
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (show t % n ≤ e.val + n by omega),
      Nat.add_mod_right, Nat.mod_eq_of_lt e.isLt]
  refine ⟨d, hd, ?_⟩
  change PWAt k (t + d) ∈ PWAuth S i
  exact hit.symm ▸ he

/-- Use the triple test inside each short window when one department
holds out. For the outside pool, compare each count with the threshold r
and use positivity to find an eligible name in every full turn. -/
theorem S_departments_v1 (elig : T_eligibility) (odd : T_odd_pool)
    (three : T_three_residues) (outside : T_outside_count) : T_departments := by
  have triple (k : ℕ) (hk : 1 ≤ k) (S : Finset (PWReader k)) (hs : S.card = 3) :
      PWPoolCount 1 S ↔ PWOddGaps S :=
    (odd k 1 hk le_rfl S).2 hs
  refine ⟨triple, ?_⟩
  intro k a r hk ha hr hodd hn
  have hg : 3 ≤ 2 * a + 1 := by omega
  have counts := (outside k a r hk ha hr hodd hn).2.2
  refine ⟨?_, ?_, ?_⟩
  · rintro S ho ⟨j, hj, hdept⟩
    apply (elig k _ _ hk hg (authAllowed S)).2.2.mpr
    intro i t
    obtain ⟨size, gaps⟩ := three k a r hk ha hr hodd hn (2 * j) (2 * j + 1)
      (by omega) (by omega) t
    have cover := (triple k hk _ size).mpr (gaps.mpr ⟨by omega, by omega⟩)
    obtain ⟨e, he⟩ := Finset.card_pos.mp (cover i)
    obtain ⟨hw, hdist⟩ := Finset.mem_filter.mp he
    obtain ⟨hp, hpos⟩ := Finset.mem_inter.mp hw
    obtain ⟨d, hd, hit⟩ := Finset.mem_image.mp hpos
    have hS : e ∈ S := by
      obtain ⟨hu, h | h⟩ := Finset.mem_filter.mp hp
      · exact ho (Finset.mem_filter.mpr ⟨hu, h⟩)
      · exact hdept (Finset.mem_filter.mpr ⟨hu, h⟩)
    refine ⟨d, Finset.mem_range.mp hd, ?_⟩
    change PWAt k (t + d) ∈ PWAuth S i
    rw [hit]
    exact Finset.mem_filter.mpr ⟨hS, hdist⟩
  · intro i
    have hc := counts i
    refine ⟨hc, ?_⟩
    intro feasible
    have bound := ((elig k _ _ hk hg (authAllowed (PWOutside k a))).1 {i}).1.mp
      feasible i (Finset.mem_singleton_self i)
    have few : (PWAuth (PWOutside k a) i).card < r := by omega
    rw [hn, Nat.mul_comm r] at bound
    exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left few (by omega : 0 < 2 * a + 1))) bound
  · apply (elig k (2 * k + 1) _ hk (by omega) (authAllowed (PWOutside k a))).2.2.mpr
    apply fullTurn
    intro i
    have := counts i
    omega

end ProtectiveWithdrawal.Cards
