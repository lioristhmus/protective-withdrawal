module

public import ProtectiveWithdrawal.Cards.Theorems.T_window_class
public import ProtectiveWithdrawal.Cards.Theorems.T_odd_pool
public import ProtectiveWithdrawal.Cards.Theorems.T_pool_blocks
public import ProtectiveWithdrawal.Cards.Theorems.T_three_residues

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma windowCount {k g : ℕ} {S : Finset (PWReader k)} :
    PWPoolWindow g S ↔ ∀ t, PWPoolCount 1 (PWWinSet S g t) := by
  constructor
  · intro w t i
    obtain ⟨d, hd, auth⟩ := w i t
    change PWAt k (t + d) ∈ PWAuth S i at auth
    obtain ⟨mem, dist⟩ := Finset.mem_filter.mp auth
    apply Finset.one_le_card.mpr
    exact ⟨PWAt k (t + d), Finset.mem_filter.mpr
      ⟨Finset.mem_inter.mpr ⟨mem, Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, rfl⟩⟩, dist⟩⟩
  · intro c i t
    obtain ⟨e, he⟩ := Finset.one_le_card.mp (c t i)
    obtain ⟨win, dist⟩ := Finset.mem_filter.mp he
    obtain ⟨mem, offsets⟩ := Finset.mem_inter.mp win
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp offsets
    exact ⟨d, Finset.mem_range.mp hd, Finset.mem_filter.mpr ⟨mem, dist⟩⟩

private def firstBlock {k : ℕ} (S : Finset (PWReader k)) (g : ℕ) : Finset ℕ :=
  (Finset.range g).filter fun d => PWAt k d ∈ S

private lemma firstSize {k g : ℕ} (S : Finset (PWReader k)) (hg : g ≤ 2 * k + 1) :
    (firstBlock S g).card = (PWWinSet S g 0).card := by
  refine Finset.card_bij (fun d _ => PWAt k d) ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd, mem⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_inter.mpr ⟨mem, Finset.mem_image.mpr ⟨d, hd, by rw [Nat.zero_add]⟩⟩
  · intro d hd e he eq
    have h := congrArg Fin.val eq
    change d % (2 * k + 1) = e % (2 * k + 1) at h
    rwa [Nat.mod_eq_of_lt ((Finset.mem_range.mp (Finset.mem_filter.mp hd).1).trans_le hg),
      Nat.mod_eq_of_lt ((Finset.mem_range.mp (Finset.mem_filter.mp he).1).trans_le hg)] at h
  · intro i hi
    obtain ⟨mem, offsets⟩ := Finset.mem_inter.mp hi
    obtain ⟨d, hd, eq⟩ := Finset.mem_image.mp offsets
    rw [Nat.zero_add] at eq
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, eq.symm ▸ mem⟩, eq⟩

private def triplePool (k a u v : ℕ) : Finset (PWReader k) :=
  Finset.univ.filter fun e : PWReader k =>
    e.val % (2 * a + 1) = 2 * a ∨ e.val % (2 * a + 1) = u ∨ e.val % (2 * a + 1) = v

private lemma extractTriple {k a : ℕ} {S : Finset (PWReader k)}
    (hg : 2 * a + 1 ≤ 2 * k + 1) (outside : PWOutside k a ⊆ S)
    (size : (PWWinSet S (2 * a + 1) 0).card = 3)
    (period : ∀ i : PWReader k, i ∈ S ↔ PWAt k (i.val % (2 * a + 1)) ∈ S) :
    ∃ u v, u < v ∧ v < 2 * a ∧ S = triplePool k a u v := by
  let B := firstBlock S (2 * a + 1)
  have last : 2 * a ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), outside ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change (2 * a % (2 * k + 1)) % (2 * a + 1) = 2 * a
    rw [Nat.mod_eq_of_lt (show 2 * a < 2 * k + 1 by omega),
      Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
  have two : (B.erase (2 * a)).card = 2 := by
    rw [Finset.card_erase_of_mem last, show B.card = 3 from (firstSize S hg).trans size]
  obtain ⟨x, y, ne, pair⟩ := Finset.card_eq_two.mp two
  have sorted : ∃ u v : ℕ, u < v ∧ B.erase (2 * a) = {u, v} := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨x, y, h, pair⟩
    · exact ⟨y, x, h, pair.trans (Finset.pair_comm x y)⟩
  obtain ⟨u, v, huv, uv⟩ := sorted
  have hv : v < 2 * a := by
    have vm : v ∈ B.erase (2 * a) := by simp [uv]
    obtain ⟨vn, vb⟩ := Finset.mem_erase.mp vm
    have := Finset.mem_range.mp (Finset.mem_filter.mp vb).1
    omega
  refine ⟨u, v, huv, hv, ?_⟩
  have full : B = {2 * a, u, v} := by
    calc
      B = insert (2 * a) (B.erase (2 * a)) := (Finset.insert_erase last).symm
      _ = _ := by rw [uv]
  apply Finset.ext
  intro i
  have rem : i.val % (2 * a + 1) ∈ B ↔ PWAt k (i.val % (2 * a + 1)) ∈ S := by
    dsimp only [B, firstBlock]
    rw [Finset.mem_filter, Finset.mem_range, and_iff_right (Nat.mod_lt _ (Nat.succ_pos _))]
  rw [period i, ← rem, full]
  simp only [triplePool, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Apply the one-name count test in each window. Equality makes the pool
periodic, so the ordered pair of additional offsets in the first block
determines it. The triple test determines their parities in both directions. -/
theorem S_window_class_v1 (odd : T_odd_pool) (blocks : T_pool_blocks)
    (three : T_three_residues) : T_window_class := by
  unfold T_window_class
  intro k a r hk ha hr hrOdd n S outside
  have hg : 2 * a + 1 ≤ 2 * k + 1 := by
    rw [n]
    exact Nat.le_mul_of_pos_left _ (show 0 < r by omega)
  have b := blocks k (2 * a + 1) r (by omega) (by omega) n S
  have bounds (w : PWPoolWindow (2 * a + 1) S) :=
    b.1 (fun t => (odd k 1 hk (by decide) _).1 (windowCount.mp w t))
  refine ⟨fun w => (bounds w).1, ?_⟩
  constructor
  · rintro ⟨w, size⟩
    obtain ⟨sizes, period⟩ := (bounds w).2 size
    obtain ⟨u, v, huv, hv, eq⟩ := extractTriple hg outside (sizes 0) period
    have gaps := ((odd k 1 hk (by decide) _).2 (sizes 0)).mp (windowCount.mp w 0)
    rw [eq] at gaps
    obtain ⟨evenU, oddV⟩ := (three k a r hk ha hr hrOdd n u v huv hv 0).2.mp gaps
    refine ⟨u / 2, v / 2, by omega, by omega, ?_⟩
    change S = triplePool k a (2 * (u / 2)) (2 * (v / 2) + 1)
    rwa [show 2 * (u / 2) = u by omega, show 2 * (v / 2) + 1 = v by omega]
  · rintro ⟨j, h, jh, ha', eq⟩
    have test (t : ℕ) : (PWWinSet S (2 * a + 1) t).card = 3 ∧
        PWOddGaps (PWWinSet S (2 * a + 1) t) := by
      rw [eq]
      have tr := three k a r hk ha hr hrOdd n (2 * j) (2 * h + 1) (by omega) (by omega) t
      exact ⟨tr.1, tr.2.mpr ⟨by omega, by omega⟩⟩
    constructor
    · apply windowCount.mpr
      intro t
      exact ((odd k 1 hk (by decide) _).2 (test t).1).mpr (test t).2
    · have period : ∀ i : PWReader k, i ∈ S ↔ PWAt k (i.val % (2 * a + 1)) ∈ S := by
        intro i
        have lt := Nat.mod_lt i.val (Nat.succ_pos (2 * a))
        rw [eq]
        simp only [PWPair, PWAt, Finset.mem_filter, Finset.mem_univ, true_and,
          Nat.mod_eq_of_lt (lt.trans_le hg), Nat.mod_eq_of_lt lt]
      calc
        S.card = r * (firstBlock S (2 * a + 1)).card := b.2 period
        _ = 3 * r := by rw [firstSize S hg, (test 0).1, Nat.mul_comm]

end ProtectiveWithdrawal.Cards
