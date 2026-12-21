module

public import ProtectiveWithdrawal.Cards.Theorems.T_fifteen
public import ProtectiveWithdrawal.Cards.Theorems.T_eligibility
public import ProtectiveWithdrawal.Cards.Theorems.T_departments
public import ProtectiveWithdrawal.Cards.Theorems.T_affordable
public import ProtectiveWithdrawal.Cards.Theorems.T_minimal_pool
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

namespace ProtectiveWithdrawal.Cards

open Polynomial

private lemma productTwo (p q : Polynomial ℕ) :
    (p * q).coeff 2 =
      p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp [Finset.sum_range_succ]
  rfl

private lemma cubeTwo : ((1 + 3 * X + X ^ 2 : Polynomial ℕ) ^ 3).coeff 2 = 30 := by
  let p : Polynomial ℕ := 1 + 3 * X + X ^ 2
  have h0 : p.coeff 0 = 1 := by simp [p, coeff_X_pow]
  have h1 : p.coeff 1 = 3 := by simp [p, coeff_X_pow, coeff_one]
  have h2 : p.coeff 2 = 1 := by simp [p, coeff_X_pow, coeff_X, coeff_one]
  change (p ^ 3).coeff 2 = 30
  rw [pow_succ, pow_two, productTwo, productTwo, mul_coeff_one, mul_coeff_zero, h0, h1, h2]
  decide

private lemma blockTwo :
    (∑ t ∈ Finset.range (2 + 1), C (Nat.choose (2 + t) (2 * t)) * X ^ t : Polynomial ℕ) =
      1 + 3 * X + X ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change C (1 : ℕ) * X ^ 0 + C (3 : ℕ) * X ^ 1 + C (1 : ℕ) * X ^ 2 = _
  simp

private lemma permitted (S : Finset (PWReader 7)) : PWAllowable (PWAuth S) :=
  fun _ _ he => (Finset.mem_filter.mp he).2

private lemma capValue : ((4 * 7 + 1 : ℕ) : ℝ) = 29 := by
  change ((29 : ℕ) : ℝ) = 29
  simp

private lemma spacing (elig : T_eligibility) (O : Finset (PWReader 7))
    (one : PWAuth O 1 = {9}) (turn : PWMinimum 15 Finset.univ (PWAuth O) 29)
    (g : ℕ) (hg : 3 ≤ g) :
    ((∃ B : ℝ, PWFeasible g Finset.univ (PWAuth O) B) ↔ 15 ≤ g) ∧
    (15 ≤ g → PWMinimum g Finset.univ (PWAuth O) 29) := by
  have h := elig 7 g _ (by decide) hg (permitted O)
  have hw := (elig 7 15 _ (by decide) (by decide) (permitted O)).2.2
  rw [capValue] at hw
  have test := h.2.2
  rw [capValue] at test
  have more (hge : 15 ≤ g) : PWMinimum g Finset.univ (PWAuth O) 29 := by
    apply test.mpr
    intro i t
    obtain ⟨d, hd, hit⟩ := hw.mp turn i t
    exact ⟨d, lt_of_lt_of_le hd hge, hit⟩
  refine ⟨⟨?_, fun hge => ⟨29, (more hge).1⟩⟩, more⟩
  intro feasible
  have lower := (h.1 Finset.univ).1.mp feasible 1 (Finset.mem_univ _)
  rw [one, Finset.card_singleton, Nat.mul_one] at lower
  exact lower

/-- Specialize the department and exception results to two departments
and three blocks. Only the individual sets and their counts need finite
checks. A single eligible holder forces the spacing threshold. -/
theorem S_fifteen_v1 (elig : T_eligibility) (dept : T_departments)
    (afford : T_affordable) (minimal : T_minimal_pool) : T_fifteen := by
  unfold T_fifteen
  intro U V O all four six good sharp counts
  obtain ⟨retained, outside, turn⟩ := dept.2 7 2 3 (by decide) le_rfl le_rfl rfl rfl
  rw [capValue] at retained turn
  have one : PWAuth O 1 = {9} := by unfold O; decide +kernel
  have gap := spacing elig O one turn
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, fun i => (outside i).2⟩,
    ?_, ?_, gap, ?_, ?_⟩
  · unfold U V O all
    decide +kernel
  · unfold all
    decide +kernel
  · exact retained all (Finset.subset_univ _) ⟨0, by decide, Finset.subset_univ _⟩
  · unfold counts O V
    decide +kernel
  · exact retained (O ∪ V) (fun _ he => Finset.mem_union.mpr (.inl he))
      ⟨1, by decide, fun _ he => Finset.mem_union.mpr (.inr he)⟩
  · unfold counts O U
    decide +kernel
  · exact retained (O ∪ U) (fun _ he => Finset.mem_union.mpr (.inl he))
      ⟨0, by decide, fun _ he => Finset.mem_union.mpr (.inr he)⟩
  · refine ⟨fun i => (outside i).1, ⟨1, ?_⟩, ⟨0, ?_⟩⟩
    · rw [one, Finset.card_singleton]
    · unfold O
      decide +kernel
  · exact fun feasible => (by decide : ¬ 15 ≤ 5) ((gap 5 (by decide)).1.mp feasible)
  · unfold all U V O
    decide +kernel
  · obtain ⟨p, causal, works⟩ := turn.1
    refine ⟨p, causal, ?_⟩
    intro a single
    have legal : PWLegal 15 all a :=
      ⟨fun _ _ _ => Finset.mem_univ _, fun s t h hs ht => (h.ne (single s t hs ht)).elim⟩
    obtain ⟨honors, loads⟩ := works a legal
    refine ⟨?_, loads⟩
    intro S ho t i req
    obtain ⟨mem, dist⟩ := Finset.mem_filter.mp (honors t i req)
    exact Finset.mem_filter.mpr ⟨ho mem, dist⟩
  · obtain ⟨rule, _, total⟩ := afford 7 2 3 (by decide) le_rfl le_rfl rfl rfl
    have n : (four \ O).card = 4 := by unfold four O; decide +kernel
    have choices : counts four 3 4 := by unfold counts four O; decide +kernel
    have ok : good four := by
      apply ((elig 7 5 _ (by decide) (by decide) (permitted four)).1 all).1.mpr
      intro i _
      have := choices.1 i
      omega
    have odd := ((rule four (fun _ he => Finset.mem_union.mpr (.inl he))).2 n).mp ok
    rw [blockTwo] at total
    exact ⟨fun S ho => (rule S ho).1, n, choices, ok, odd, total.trans cubeTwo, cubeTwo⟩
  · have result := minimal 7 2 3 (by decide) le_rfl le_rfl rfl rfl
    rw [capValue] at result
    obtain ⟨rule, total, _⟩ := result
    have uu : PWPair 7 2 0 0 = O ∪ U := by unfold O U; decide +kernel
    have vv : PWPair 7 2 1 1 = O ∪ V := by unfold O V; decide +kernel
    have uv : PWPair 7 2 0 1 = six := by unfold six O; decide +kernel
    have classify (S : Finset (PWReader 7)) (ho : O ⊆ S) :
        (sharp S ∧ (S \ O).card = 6) ↔ S = O ∪ U ∨ S = O ∪ V ∨ S = six := by
      refine (rule S ho).2.trans ?_
      constructor
      · rintro ⟨j, h, hj, hh, rfl⟩
        have : (j = 0 ∧ h = 0) ∨ (j = 1 ∧ h = 1) ∨ (j = 0 ∧ h = 1) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl uu
        · exact .inr (.inl vv)
        · exact .inr (.inr uv)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, 0, le_rfl, by decide, uu.symm⟩
        · exact ⟨1, 1, le_rfl, by decide, vv.symm⟩
        · exact ⟨0, 1, by decide, by decide, uv.symm⟩
    have split := (classify six (fun _ he =>
      Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl he))))).mpr (.inr (.inr rfl))
    refine ⟨fun S ho => (rule S ho).1, split.2, ?_, ?_, split.1, classify, total⟩
    · unfold six O U
      decide +kernel
    · unfold six O V
      decide +kernel

end ProtectiveWithdrawal.Cards
