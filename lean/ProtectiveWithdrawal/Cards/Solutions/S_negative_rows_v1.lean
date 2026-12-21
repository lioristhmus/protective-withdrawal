module

public import ProtectiveWithdrawal.Cards.Theorems.T_negative_rows

@[expose] public section

namespace ProtectiveWithdrawal.Cards

set_option Elab.async false

private def chunk (f : ℕ → Bool) (s e : ℕ) : Prop :=
  ∀ i, s ≤ i → i < e → f i = true

private theorem base {f : ℕ → Bool} {s e : ℕ}
    (h : ((List.range (e - s)).all fun k => f (s + k)) = true) :
    chunk f s e := by
  intro i lo hi
  have hm : i - s ∈ List.range (e - s) := List.mem_range.mpr (by omega)
  have hv : f (s + (i - s)) = true := List.all_eq_true.mp h _ hm
  rwa [Nat.add_sub_of_le lo] at hv

private theorem join (m : ℕ) {f : ℕ → Bool} {s e : ℕ}
    (a : chunk f s m) (b : chunk f m e) : chunk f s e := by
  intro i lo hi
  by_cases h : i < m
  · exact a i lo h
  · exact b i (Nat.le_of_not_gt h) hi

private theorem bisect {f : ℕ → Bool} {s e : ℕ}
    (a : chunk f s ((s+e)/2)) (b : chunk f ((s+e)/2) e) : chunk f s e :=
  join _ a b

attribute [local irreducible] PWNegRow PWNegBook PWReplies

set_option maxHeartbeats 20000000

private def row := PWNegRow PWNegBook PWReplies

-- For action zero, test failure of five quiet rounds.
private theorem dead : chunk row 0 307 := by
  iterate 4 (all_goals apply bisect)
  all_goals (apply base; decide +kernel)

-- Each quiet row tests fifteen choices.
private theorem quietFirst : chunk row 307 1106 := by
  iterate 5 (all_goals apply bisect)
  all_goals (apply base; decide +kernel)

private theorem quietLast : chunk row 1106 1905 := by
  iterate 5 (all_goals apply bisect)
  all_goals (apply base; decide +kernel)

-- All 252 continuations occur in each forced row. Use smaller batches.
private theorem forceFour : chunk row 1905 1940 := by
  iterate 3 (all_goals apply bisect)
  all_goals (apply base; decide +kernel)

private theorem forceNine : chunk row 1940 2064 := by
  iterate 5 (all_goals apply bisect)
  all_goals (apply base; decide +kernel)

private theorem forceFourteen : chunk row 2064 2107 := by
  iterate 3 (all_goals apply bisect)
  all_goals (apply base; decide +kernel)

/-- Join the half-open intervals checked by kernel reduction. -/
theorem S_negative_rows_v1 : T_negative_rows := by
  have complete : chunk row 0 2107 :=
    join 1905 (join 307 dead (join 1106 quietFirst quietLast))
      (join 1940 forceFour (join 2064 forceNine forceFourteen))
  exact fun i hi => complete i (Nat.zero_le i) hi

end ProtectiveWithdrawal.Cards
