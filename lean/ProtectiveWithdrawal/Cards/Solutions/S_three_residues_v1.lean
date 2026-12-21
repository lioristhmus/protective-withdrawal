module

public import ProtectiveWithdrawal.Cards.Theorems.T_three_residues
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma oneWrap {x y n : ℕ} (hx : x < n + n) (hy : y < n) :
    x % n = y ↔ x = y ∨ x = y + n := by
  by_cases h : x < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),
      Nat.mod_eq_of_lt (show x - n < n by omega)]
    omega

private lemma relativeEq {k t x y : ℕ}
    (hx : x < (2 * k + 1) + (2 * k + 1)) (hy : y < 2 * k + 1) :
    PWAt k (t + x) = PWAt k (t + y) ↔ x = y ∨ x = y + (2 * k + 1) := by
  rw [← oneWrap hx hy, Fin.ext_iff]
  change t + x ≡ t + y [MOD 2 * k + 1] ↔ _
  rw [Nat.ModEq.add_iff_left Nat.ModEq.rfl]
  change x % (2 * k + 1) = y % (2 * k + 1) ↔ _
  rw [Nat.mod_eq_of_lt hy]

private def firstHit {k : ℕ} (W : Finset (PWReader k)) (s d : ℕ) : Prop :=
  PWAt k (s + d) ∈ W ∧ ∀ j : ℕ, 0 < j → j < d → PWAt k (s + j) ∉ W

private lemma firstUnique {k : ℕ} {W : Finset (PWReader k)} {s t d e : ℕ}
    (h : PWAt k s = PWAt k t) (hd : 0 < d) (he : 0 < e)
    (a : firstHit W s d) (b : firstHit W t e) : d = e := by
  have shift (j : ℕ) : PWAt k (s + j) = PWAt k (t + j) := by
    have hmod : s ≡ t [MOD 2 * k + 1] := congrArg Fin.val h
    exact Fin.ext (hmod.add_right j)
  rcases lt_trichotomy d e with hlt | heq | hgt
  · exact False.elim (b.2 d hd hlt (shift d ▸ a.1))
  · exact heq
  · exact False.elim (a.2 e he hgt ((shift e).symm ▸ b.1))

-- Use the unwrapped order, keeping the gap from the last to the first
-- point in the whole cycle. Its parity follows from the other two.
private lemma tripleGaps {k t p q z : ℕ} (hp : p < q) (hq : q < z)
    (hz : z < 2 * k + 1) :
    let W : Finset (PWReader k) := {PWAt k (t + p), PWAt k (t + q), PWAt k (t + z)}
    W.card = 3 ∧ (PWOddGaps W ↔ (q - p) % 2 = 1 ∧ (z - q) % 2 = 1) := by
  intro W
  have mem (s : ℕ) : PWAt k s ∈ W ↔ PWAt k s = PWAt k (t + p) ∨
      PWAt k s = PWAt k (t + q) ∨ PWAt k s = PWAt k (t + z) := by
    simp only [W, Finset.mem_insert, Finset.mem_singleton]
  have pos (i j : ℕ) (hi : i < 2 * k + 1) (hj : j ≤ 2 * k + 1) :
      PWAt k (t + i + j) ∈ W ↔
        (i + j = p ∨ i + j = p + (2 * k + 1)) ∨
        (i + j = q ∨ i + j = q + (2 * k + 1)) ∨
        (i + j = z ∨ i + j = z + (2 * k + 1)) := by
    have bound : i + j < (2 * k + 1) + (2 * k + 1) := by omega
    rw [Nat.add_assoc, mem, relativeEq bound (show p < 2 * k + 1 by omega),
      relativeEq bound (show q < 2 * k + 1 by omega), relativeEq bound hz]
  constructor
  · have inj (i j : ℕ) (h : i < j) (hj : j < 2 * k + 1) :
        PWAt k (t + i) ≠ PWAt k (t + j) := by
      intro he
      have := (relativeEq (t := t) (x := i) (by omega) hj).mp he
      omega
    simp [W, inj p q hp (by omega), inj p z (by omega) hz, inj q z hq hz]
  have nextP : firstHit W (t + p) (q - p) := by
    constructor
    · rw [pos p (q - p) (by omega) (by omega)]
      omega
    · intro j hj h
      rw [pos p j (by omega) (by omega)]
      omega
  have nextQ : firstHit W (t + q) (z - q) := by
    constructor
    · rw [pos q (z - q) (by omega) (by omega)]
      omega
    · intro j hj h
      rw [pos q j (by omega) (by omega)]
      omega
  have nextZ : firstHit W (t + z) (p + (2 * k + 1) - z) := by
    constructor
    · rw [pos z (p + (2 * k + 1) - z) hz (by omega)]
      omega
    · intro j hj h
      rw [pos z j hz (by omega)]
      omega
  constructor
  · intro h
    exact ⟨h (t + p) (q - p) (by omega) (by omega) ((mem _).2 (.inl rfl))
        nextP.1 nextP.2,
      h (t + q) (z - q) (by omega) (by omega) ((mem _).2 (.inr (.inl rfl)))
        nextQ.1 nextQ.2⟩
  · rintro ⟨h₁, h₂⟩ s d hd _ hs he hn
    have hit : firstHit W s d := ⟨he, hn⟩
    rcases (mem s).mp hs with h | h | h
    · rw [firstUnique h hd (by omega) hit nextP]
      exact h₁
    · rw [firstUnique h hd (by omega) hit nextQ]
      exact h₂
    · rw [firstUnique h hd (by omega) hit nextZ]
      omega

private lemma windowTriple {k g t p q z : ℕ} {S : Finset (PWReader k)}
    (hg : g ≤ 2 * k + 1) (hp : p < q) (hq : q < z) (hz : z < g)
    (hits : ∀ d < g, PWAt k (t + d) ∈ S ↔ d = p ∨ d = q ∨ d = z) :
    (PWWinSet S g t).card = 3 ∧
    (PWOddGaps (PWWinSet S g t) ↔ (q - p) % 2 = 1 ∧ (z - q) % 2 = 1) := by
  have eq : PWWinSet S g t = {PWAt k (t + p), PWAt k (t + q), PWAt k (t + z)} := by
    ext e
    simp only [PWWinSet, Finset.mem_inter, Finset.mem_image, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, d, hd, rfl⟩
      rcases (hits d hd).mp he with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨(hits p (by omega)).mpr (.inl rfl), p, by omega, rfl⟩
      · exact ⟨(hits q (by omega)).mpr (.inr (.inl rfl)), q, by omega, rfl⟩
      · exact ⟨(hits z hz).mpr (.inr (.inr rfl)), z, hz, rfl⟩
  rw [eq]
  exact tripleGaps hp hq (hz.trans_le hg)

/-- The starting residue selects one of three cyclic orders. A residue
below the start is lifted by one block before subtracting the start. -/
theorem S_three_residues_v1 : T_three_residues := by
  unfold T_three_residues
  intro k a r _hk _ha hr _hrOdd hkr u v huv hv S t
  let g := 2 * a + 1
  have hg : g ≤ 2 * k + 1 := by
    rw [hkr]
    exact Nat.le_mul_of_pos_left g (show 0 < r by omega)
  have dvd : g ∣ 2 * k + 1 := ⟨r, hkr.trans (Nat.mul_comm r g)⟩
  let b := t % g
  have hb : b < g := Nat.mod_lt _ (Nat.succ_pos _)
  have mem (d : ℕ) (hd : d < g) :
      PWAt k (t + d) ∈ S ↔ (b + d = 2 * a ∨ b + d = 2 * a + g) ∨
        (b + d = u ∨ b + d = u + g) ∨ (b + d = v ∨ b + d = v + g) := by
    have bound : b + d < g + g := by omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, PWAt]
    rw [Nat.mod_mod_of_dvd _ dvd, ← show (b + d) % g = (t + d) % g from Nat.mod_add_mod _ _ _,
      oneWrap bound (show 2 * a < g by omega), oneWrap bound (show u < g by omega),
      oneWrap bound (show v < g by omega)]
  have applyOrder (p q z : ℕ) (hp : p < q) (hq : q < z) (hz : z < g)
      (hits : ∀ d < g, PWAt k (t + d) ∈ S ↔ d = p ∨ d = q ∨ d = z)
      (par : (q - p) % 2 = 1 ∧ (z - q) % 2 = 1 ↔ u % 2 = 0 ∧ v % 2 = 1) :
      (PWWinSet S g t).card = 3 ∧ (PWOddGaps (PWWinSet S g t) ↔ u % 2 = 0 ∧ v % 2 = 1) := by
    have h := windowTriple hg hp hq hz hits
    exact ⟨h.1, h.2.trans par⟩
  by_cases hu : b ≤ u
  · apply applyOrder (u - b) (v - b) (2 * a - b) (by omega) (by omega) (by omega)
    · intro d hd
      rw [mem d hd]
      omega
    · omega
  by_cases hw : b ≤ v
  · apply applyOrder (v - b) (2 * a - b) (u + g - b) (by omega) (by omega) (by omega)
    · intro d hd
      rw [mem d hd]
      omega
    · omega
  · apply applyOrder (2 * a - b) (u + g - b) (v + g - b) (by omega) (by omega) (by omega)
    · intro d hd
      rw [mem d hd]
      omega
    · omega

end ProtectiveWithdrawal.Cards
