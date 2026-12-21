module

public import ProtectiveWithdrawal.Cards.Theorems.T_checked_corners
public import ProtectiveWithdrawal.Cards.Theorems.T_positive_levels
public import ProtectiveWithdrawal.Cards.Theorems.T_level_order
public import ProtectiveWithdrawal.Cards.Theorems.T_negative_sound
public import ProtectiveWithdrawal.Cards.Theorems.T_negative_rows

@[expose] public section

namespace ProtectiveWithdrawal.Cards

set_option Elab.async false

-- Check occurrences in a list while retaining a position for witness lookup.
private def indexed {α : Type} (f : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | s, x :: xs => f s x && indexed f (s+1) xs

private lemma indexedAt {α : Type} {f : ℕ → α → Bool} {s : ℕ} {xs : List α}
    (h : indexed f s xs = true) {x : α} (hx : x ∈ xs) : ∃ i, f i x = true := by
  induction xs generalizing s with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a xs ih =>
    rw [indexed, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨s, h.1⟩
    · exact ih h.2 hm

-- Divide checks at block boundaries. Every sublist is tested, including
-- the last short one. Positions only select witnesses, never domain points.
private def coverage (f : ℕ → ℕ → Bool) : ℕ → ℕ → List (List ℕ) → Prop
  | 0, s, xs =>
    indexed (fun i ys => indexed (fun j b => f (s + 32*i + j) b) 0 ys) 0 xs = true
  | n+1, s, xs =>
    coverage f n s (xs.take (9 * 2^n)) ∧
    coverage f n (s + 32 * (9 * 2^n)) (xs.drop (9 * 2^n))

private lemma perPoint {f : ℕ → ℕ → Bool} {n s : ℕ} {xs : List (List ℕ)}
    (h : coverage f n s xs) : ∀ b ∈ xs.flatten, ∃ i, f i b = true := by
  induction n generalizing s xs with
  | zero =>
    rw [coverage] at h
    intro b hb
    obtain ⟨ys, hy, hm⟩ := List.mem_flatten.mp hb
    obtain ⟨i, hi⟩ := indexedAt h hy
    obtain ⟨j, hj⟩ := indexedAt hi hm
    exact ⟨s + 32*i + j, hj⟩
  | succ n ih =>
    rw [coverage] at h
    intro b hb
    obtain ⟨ys, hy, hm⟩ := List.mem_flatten.mp hb
    rw [← List.take_append_drop (9 * 2^n) xs, List.mem_append] at hy
    rcases hy with hu | hu
    · exact ih h.1 b (List.mem_flatten.mpr ⟨ys, hu, hm⟩)
    · exact ih h.2 b (List.mem_flatten.mpr ⟨ys, hu, hm⟩)

private def inCube (b : ℕ) := (b &&& (7 * PWOnes)) == b && PWPackedWithin b 4

private lemma unpack (ho : T_level_order) {b : ℕ} (h : inCube b = true) :
    ∃ x : PWRecState, (∀ i, x i ≤ 4) ∧ PWPack x = b := by
  apply ho.1 b
  simpa only [inCube, Bool.and_eq_true, beq_iff_eq] using h

private def posTest (_ b : ℕ) := inCube b

private def negTest (t : PWNegTable) (d : ℕ) (roots : ℕ → ℕ) (i b : ℕ) :=
  inCube b && PWNegLink t d (4 * PWOnes - b) (roots i)

private lemma positive (ho : T_level_order) {d n : ℕ} {xs : List (List ℕ)}
    (hp : ∀ b ∈ xs.flatten, PWLevel d (PWOrbit b)) (hc : coverage posTest n 0 xs) :
    ∀ b ∈ xs.flatten, (∃ x : PWRecState, (∀ i, x i ≤ 4) ∧ PWPack x = b) ∧
      PWLevel d (PWOrbit b) := by
  intro b hb
  obtain ⟨_, hi⟩ := perPoint hc b hb
  exact ⟨unpack ho hi, hp b hb⟩

private lemma negative (ho : T_level_order) {t : PWNegTable}
    (hs : ∀ j y cert, PWNegLink t j y cert = true → ¬ PWLevel j (PWOrbit y))
    {d n : ℕ} {roots : ℕ → ℕ} {xs : List (List ℕ)}
    (hc : coverage (negTest t d roots) n 0 xs) :
    ∀ b ∈ xs.flatten, (∃ x : PWRecState, (∀ i, x i ≤ 4) ∧ PWPack x = b) ∧
      ¬ PWLevel d (PWOrbit (4 * PWOnes - b)) := by
  intro b hb
  obtain ⟨i, hi⟩ := perPoint hc b hb
  rw [negTest, Bool.and_eq_true] at hi
  exact ⟨unpack ho hi.1, hs d _ (roots i) hi.2⟩

attribute [local irreducible] PWNegLink PWNegBook PWPos10 PWNeg10 PWPos11 PWNeg11

set_option maxHeartbeats 30000000

private theorem pos11 : coverage posTest 0 0 PWPos11 := by
  rw [coverage]
  decide +kernel

private theorem neg11 : coverage (negTest PWNegBook 11 PWNegBook.2.2.2) 0 0 PWNeg11 := by
  rw [coverage]
  decide +kernel

private lemma divide {f : ℕ → ℕ → Bool} {n s : ℕ} {xs : List (List ℕ)}
    (hl : coverage f n s (xs.take (9 * 2^n)))
    (hr : coverage f n (s + 32 * (9 * 2^n)) (xs.drop (9 * 2^n))) :
    coverage f (n+1) s xs := by
  rw [coverage]
  exact ⟨hl, hr⟩

private theorem pos10 : coverage posTest 3 0 PWPos10 := by
  iterate 3 (all_goals apply divide)
  all_goals (rw [coverage]; decide +kernel)

private theorem neg10 : coverage (negTest PWNegBook 10 PWNegBook.2.2.1) 5 0 PWNeg10 := by
  iterate 5 (all_goals apply divide)
  all_goals (rw [coverage]; decide +kernel)

/-- Combine the cube checks with the positive level tests. For a negative
bound, use a checked link for its reflection and the verified row table. -/
theorem S_checked_corners_v1 (hp : T_positive_levels) (ho : T_level_order)
    (hs : T_negative_sound) (hr : T_negative_rows) : T_checked_corners :=
  ⟨⟨positive ho hp.1 pos11, negative ho (hs PWNegBook hr) neg11⟩,
    ⟨positive ho hp.2 pos10, negative ho (hs PWNegBook hr) neg10⟩⟩

end ProtectiveWithdrawal.Cards
