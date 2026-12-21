module

public import ProtectiveWithdrawal.Cards.Theorems.T_wide_d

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

private def pos10 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 10) PWData10_10.1
      PWData10_11.2.1 PWData10_10.2.1 j

private theorem pos10_0 : Span pos10 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos10 PWWideBlock; decide +kernel)

private theorem pos10_16 : Span pos10 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos10 PWWideBlock; decide +kernel)

private theorem pos10_32 : Span pos10 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos10 PWWideBlock; decide +kernel)

private theorem pos10_48 : Span pos10 48 64 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos10 PWWideBlock; decide +kernel)

private theorem pos10_64 : Span pos10 64 80 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos10 PWWideBlock; decide +kernel)

private theorem pos10_80 : Span pos10 80 96 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos10 PWWideBlock; decide +kernel)

private theorem pos10_96 : Span pos10 96 112 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos10 PWWideBlock; decide +kernel)

private theorem pos10_112 : Span pos10 112 128 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos10 PWWideBlock; decide +kernel)

private theorem pos10_128 : Span pos10 128 144 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos10 PWWideBlock; decide +kernel)

private theorem pos10_144 : Span pos10 144 160 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos10 PWWideBlock; decide +kernel)

private theorem pos10_160 : Span pos10 160 176 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos10 PWWideBlock; decide +kernel)

private theorem pos10_176 : Span pos10 176 183 := by
  iterate 1 (all_goals apply bisect)
  all_goals (apply batch; unfold pos10 PWWideBlock; decide +kernel)

private theorem pos10Step :
    PWWideStep false 1848 (PWWidePosMasks 10) PWData10_10.1
      PWData10_11.2.1 PWData10_10.2.1 := by
  refine finish (n := 183) (by decide +kernel) ?_
  exact (glue (glue (glue pos10_0 (glue pos10_16 pos10_32))
    (glue pos10_48 (glue pos10_64 pos10_80)))
    (glue (glue pos10_96 (glue pos10_112 pos10_128))
    (glue pos10_144 (glue pos10_160 pos10_176))))

private def neg10 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 10) PWData10_10.1
      PWData10_11.2.2 PWData10_10.2.2 j

private theorem neg10_0 : Span neg10 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg10 PWWideBlock; decide +kernel)

private theorem neg10_16 : Span neg10 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg10 PWWideBlock; decide +kernel)

private theorem neg10_32 : Span neg10 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg10 PWWideBlock; decide +kernel)

private theorem neg10_48 : Span neg10 48 64 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg10 PWWideBlock; decide +kernel)

private theorem neg10_64 : Span neg10 64 80 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg10 PWWideBlock; decide +kernel)

private theorem neg10_80 : Span neg10 80 96 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg10 PWWideBlock; decide +kernel)

private theorem neg10_96 : Span neg10 96 112 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg10 PWWideBlock; decide +kernel)

private theorem neg10_112 : Span neg10 112 128 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg10 PWWideBlock; decide +kernel)

private theorem neg10_128 : Span neg10 128 144 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg10 PWWideBlock; decide +kernel)

private theorem neg10_144 : Span neg10 144 160 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg10 PWWideBlock; decide +kernel)

private theorem neg10_160 : Span neg10 160 176 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg10 PWWideBlock; decide +kernel)

private theorem neg10_176 : Span neg10 176 183 := by
  iterate 1 (all_goals apply bisect)
  all_goals (apply batch; unfold neg10 PWWideBlock; decide +kernel)

private theorem neg10Step :
    PWWideStep true 8280 (PWWideNegMasks 10) PWData10_10.1
      PWData10_11.2.2 PWData10_10.2.2 := by
  refine finish (n := 183) (by decide +kernel) ?_
  exact (glue (glue (glue neg10_0 (glue neg10_16 neg10_32))
    (glue neg10_48 (glue neg10_64 neg10_80)))
    (glue (glue neg10_96 (glue neg10_112 neg10_128))
    (glue neg10_144 (glue neg10_160 neg10_176))))

/-- Check each block against the decoded parent rows, including row zero
and every final short block. Combine the intervals in coordinate order. -/
theorem S_wide_d_v1 : T_wide_d :=
  ⟨pos10Step, neg10Step⟩

end ProtectiveWithdrawal.Cards
