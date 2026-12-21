module

public import ProtectiveWithdrawal.Cards.Theorems.T_parity_window
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k g t : ℕ}

private lemma stepDist (s : ℕ) {d : ℕ} (hd : d < 2 * k + 1) :
    PWDist (PWAt k s) (PWAt k (s + d)) = d := by
  let n := 2 * k + 1
  have hs : s % n < n := Nat.mod_lt _ (Nat.succ_pos _)
  have hval : (PWAt k (s + d)).val = (s % n + d) % n :=
    (Nat.mod_add_mod _ _ _).symm
  unfold PWDist
  rw [hval]
  change (if s % n ≤ (s % n + d) % n then (s % n + d) % n - s % n
    else (s % n + d) % n + n - s % n) = d
  by_cases h : s % n + d < n
  · rw [Nat.mod_eq_of_lt h]
    split <;> omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),
      Nat.mod_eq_of_lt (show s % n + d - n < n by omega)]
    split <;> omega

-- Crossing the end of the lifted turn reverses the parity test.
private lemma oddOffset (t : ℕ) {d u : ℕ} (hd : d < 2 * k + 1) (hu : u < 2 * k + 1) :
    PWDist (PWAt k (t + d)) (PWAt k (t + u)) % 2 = 1 ↔
      (d ≤ u ∧ d % 2 ≠ u % 2) ∨ (u < d ∧ d % 2 = u % 2) := by
  by_cases h : d ≤ u
  · have he := stepDist (k := k) (t + d) (d := u - d) (by omega)
    rw [show t + d + (u - d) = t + u by omega] at he
    rw [he]
    omega
  · have he := stepDist (k := k) (t + d) (d := u + (2 * k + 1) - d) (by omega)
    have turn : PWAt k (t + u + (2 * k + 1)) = PWAt k (t + u) :=
      Fin.ext (Nat.add_mod_right _ _)
    rw [show t + d + (u + (2 * k + 1) - d) = t + u + (2 * k + 1) by omega, turn] at he
    rw [he]
    omega

private lemma offsetOfReader (t : ℕ) (i : PWReader k) :
    ∃ u : ℕ, u < 2 * k + 1 ∧ PWAt k (t + u) = i := by
  let n := 2 * k + 1
  have ht : t % n < n := Nat.mod_lt _ (Nat.succ_pos _)
  refine ⟨(i.val + n - t % n) % n, Nat.mod_lt _ (Nat.succ_pos _), Fin.ext ?_⟩
  change (t + (i.val + n - t % n) % n) % n = i.val
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod t, Nat.add_sub_of_le (by omega),
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma availableOffset {S : Finset (PWReader k)}
    (h : PWPoolCount 1 (PWWinSet S g t)) (i : PWReader k) :
    ∃ d : ℕ, d < g ∧ PWAt k (t + d) ∈ S ∧ PWDist (PWAt k (t + d)) i % 2 = 1 := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (h i)
  obtain ⟨hw, ho⟩ := Finset.mem_filter.mp he
  obtain ⟨hs, he'⟩ := Finset.mem_inter.mp hw
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he'
  exact ⟨d, Finset.mem_range.mp hd, hs, ho⟩

/-- Take the first available offset x and the last offset z of its parity.
Any name covering z must lie strictly between them and have the opposite
parity. Conversely, a requester sees two successive members of an
alternating triple on the same side of its offset. One covers it. -/
theorem S_parity_window_v1 : T_parity_window := by
  intro k g _hk hg S t
  constructor
  · intro h
    let A := (Finset.range g).filter fun d => PWAt k (t + d) ∈ S
    obtain ⟨d, hd, hs, _⟩ := availableOffset h (PWAt k t)
    have hn : A.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, hs⟩⟩
    let x := A.min' hn
    have hx : x ∈ A := A.min'_mem hn
    let B := A.filter fun d => d % 2 = x % 2
    have hb : B.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    let z := B.max' hb
    obtain ⟨hz, hp⟩ := Finset.mem_filter.mp (show z ∈ B from B.max'_mem hb)
    obtain ⟨hzg, hzs⟩ := Finset.mem_filter.mp hz
    have hzlt := Finset.mem_range.mp hzg
    obtain ⟨y, hy, hys, hyo⟩ := availableOffset h (PWAt k (t + z))
    have hya : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, hys⟩
    have hxy : x ≤ y := A.min'_le y hya
    rcases (oddOffset t (hy.trans_le hg) (hzlt.trans_le hg)).mp hyo with
      ⟨hyz, hne⟩ | ⟨hzy, heq⟩
    · exact ⟨x, y, z, by omega, by omega, hzlt, by omega, hne,
        (Finset.mem_filter.mp hx).2, hys, hzs⟩
    · have hle : y ≤ z := B.le_max' y (Finset.mem_filter.mpr ⟨hya, heq.trans hp⟩)
      omega
  · rintro ⟨x, y, z, hxy, hyz, hz, hp, hq, hxS, hyS, hzS⟩ i
    obtain ⟨u, hu, rfl⟩ := offsetOfReader t i
    have cover (d : ℕ) (hd : d < g) (hs : PWAt k (t + d) ∈ S)
        (ho : (d ≤ u ∧ d % 2 ≠ u % 2) ∨ (u < d ∧ d % 2 = u % 2)) :
        1 ≤ (PWAuth (PWWinSet S g t) (PWAt k (t + u))).card := by
      apply Finset.card_pos.mpr
      refine ⟨PWAt k (t + d), Finset.mem_filter.mpr ⟨?_, (oddOffset t (hd.trans_le hg) hu).mpr ho⟩⟩
      exact Finset.mem_inter.mpr ⟨hs, Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, rfl⟩⟩
    by_cases hy : y ≤ u
    · by_cases he : y % 2 = u % 2
      · exact cover x (by omega) hxS (.inl ⟨by omega, fun heq => hp (heq.trans he.symm)⟩)
      · exact cover y (by omega) hyS (.inl ⟨hy, he⟩)
    · by_cases he : y % 2 = u % 2
      · exact cover y (by omega) hyS (.inr ⟨by omega, he⟩)
      · exact cover z hz hzS (.inr ⟨by omega, by omega⟩)

end ProtectiveWithdrawal.Cards
