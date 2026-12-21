module

public import ProtectiveWithdrawal.Cards.Theorems.T_wide_b

@[expose] public section

namespace ProtectiveWithdrawal.Cards

set_option Elab.async false
set_option maxHeartbeats 30000000

-- Work with intervals of block indices. Small batches allow the kernel
-- to discard intermediate arithmetic before checking the next batch.
private def Span (p : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ j, a ≤ j → j < b → p j

private lemma batch {p : ℕ → Prop} {a b : ℕ}
    (h : ∀ i ∈ List.range (b-a), p (a+i)) : Span p a b := by
  intro j lo hi
  have hm : j-a ∈ List.range (b-a) := List.mem_range.mpr (by omega)
  have he := h _ hm
  rw [Nat.add_sub_of_le lo] at he
  exact he

private lemma glue {p : ℕ → Prop} {a b c : ℕ}
    (x : Span p a b) (y : Span p b c) : Span p a c := by
  intro j lo hi
  by_cases h : j < b
  · exact x j lo h
  · exact y j (Nat.le_of_not_gt h) hi

private lemma bisect {p : ℕ → Prop} {a b : ℕ}
    (x : Span p a ((a+b)/2)) (y : Span p ((a+b)/2) b) : Span p a b :=
  glue x y

private lemma finish {neg : Bool} {w : ℕ} {ms : List (ℕ × ℕ)}
    {edges child parent : List (List ℕ)} {n : ℕ}
    (size : parent.length = n) (h : Span (PWWideBlock neg w ms edges child parent) 0 n) :
    PWWideStep neg w ms edges child parent := by
  intro j hj
  rw [size] at hj
  exact h j (Nat.zero_le j) hj

private def pos8 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 8) PWData10_8.1
      PWData10_9.2.1 PWData10_8.2.1 j

private theorem pos8_0 : Span pos8 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos8 PWWideBlock; decide +kernel)

private theorem pos8_16 : Span pos8 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos8 PWWideBlock; decide +kernel)

private theorem pos8_32 : Span pos8 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos8 PWWideBlock; decide +kernel)

private theorem pos8_48 : Span pos8 48 64 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos8 PWWideBlock; decide +kernel)

private theorem pos8_64 : Span pos8 64 80 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos8 PWWideBlock; decide +kernel)

private theorem pos8_80 : Span pos8 80 96 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos8 PWWideBlock; decide +kernel)

private theorem pos8_96 : Span pos8 96 112 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos8 PWWideBlock; decide +kernel)

private theorem pos8_112 : Span pos8 112 128 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos8 PWWideBlock; decide +kernel)

private theorem pos8_128 : Span pos8 128 144 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos8 PWWideBlock; decide +kernel)

private theorem pos8_144 : Span pos8 144 158 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos8 PWWideBlock; decide +kernel)

private theorem pos8Step :
    PWWideStep false 1848 (PWWidePosMasks 8) PWData10_8.1
      PWData10_9.2.1 PWData10_8.2.1 := by
  refine finish (n := 158) (by decide +kernel) ?_
  exact (glue (glue (glue pos8_0 pos8_16)
    (glue pos8_32 (glue pos8_48 pos8_64)))
    (glue (glue pos8_80 pos8_96)
    (glue pos8_112 (glue pos8_128 pos8_144))))

private def neg8 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 8) PWData10_8.1
      PWData10_9.2.2 PWData10_8.2.2 j

private theorem neg8_0 : Span neg8 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg8 PWWideBlock; decide +kernel)

private theorem neg8_16 : Span neg8 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg8 PWWideBlock; decide +kernel)

private theorem neg8_32 : Span neg8 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg8 PWWideBlock; decide +kernel)

private theorem neg8_48 : Span neg8 48 64 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg8 PWWideBlock; decide +kernel)

private theorem neg8_64 : Span neg8 64 80 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg8 PWWideBlock; decide +kernel)

private theorem neg8_80 : Span neg8 80 96 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg8 PWWideBlock; decide +kernel)

private theorem neg8_96 : Span neg8 96 112 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg8 PWWideBlock; decide +kernel)

private theorem neg8_112 : Span neg8 112 128 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg8 PWWideBlock; decide +kernel)

private theorem neg8_128 : Span neg8 128 144 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg8 PWWideBlock; decide +kernel)

private theorem neg8_144 : Span neg8 144 158 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg8 PWWideBlock; decide +kernel)

private theorem neg8Step :
    PWWideStep true 8280 (PWWideNegMasks 8) PWData10_8.1
      PWData10_9.2.2 PWData10_8.2.2 := by
  refine finish (n := 158) (by decide +kernel) ?_
  exact (glue (glue (glue neg8_0 neg8_16)
    (glue neg8_32 (glue neg8_48 neg8_64)))
    (glue (glue neg8_80 neg8_96)
    (glue neg8_112 (glue neg8_128 neg8_144))))

/-- Check each block against the decoded parent rows, including row zero
and every final short block. Combine the intervals in coordinate order. -/
theorem S_wide_b_v1 : T_wide_b :=
  ⟨pos8Step, neg8Step⟩

end ProtectiveWithdrawal.Cards
