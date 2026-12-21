module

public import ProtectiveWithdrawal.Cards.Theorems.T_wide_a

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

private def pos0 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 0) PWData10_0.1
      PWData10_1.2.1 PWData10_0.2.1 j

private theorem pos0_0 : Span pos0 0 1 := by
  apply batch; unfold pos0 PWWideBlock; decide +kernel

private theorem pos0Step :
    PWWideStep false 1848 (PWWidePosMasks 0) PWData10_0.1
      PWData10_1.2.1 PWData10_0.2.1 := by
  refine finish (n := 1) (by decide +kernel) ?_
  exact pos0_0

private def neg0 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 0) PWData10_0.1
      PWData10_1.2.2 PWData10_0.2.2 j

private theorem neg0_0 : Span neg0 0 1 := by
  apply batch; unfold neg0 PWWideBlock; decide +kernel

private theorem neg0Step :
    PWWideStep true 8280 (PWWideNegMasks 0) PWData10_0.1
      PWData10_1.2.2 PWData10_0.2.2 := by
  refine finish (n := 1) (by decide +kernel) ?_
  exact neg0_0

private def pos1 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 1) PWData10_1.1
      PWData10_2.2.1 PWData10_1.2.1 j

private theorem pos1_0 : Span pos1 0 1 := by
  apply batch; unfold pos1 PWWideBlock; decide +kernel

private theorem pos1Step :
    PWWideStep false 1848 (PWWidePosMasks 1) PWData10_1.1
      PWData10_2.2.1 PWData10_1.2.1 := by
  refine finish (n := 1) (by decide +kernel) ?_
  exact pos1_0

private def neg1 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 1) PWData10_1.1
      PWData10_2.2.2 PWData10_1.2.2 j

private theorem neg1_0 : Span neg1 0 1 := by
  apply batch; unfold neg1 PWWideBlock; decide +kernel

private theorem neg1Step :
    PWWideStep true 8280 (PWWideNegMasks 1) PWData10_1.1
      PWData10_2.2.2 PWData10_1.2.2 := by
  refine finish (n := 1) (by decide +kernel) ?_
  exact neg1_0

private def pos2 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 2) PWData10_2.1
      PWData10_3.2.1 PWData10_2.2.1 j

private theorem pos2_0 : Span pos2 0 1 := by
  apply batch; unfold pos2 PWWideBlock; decide +kernel

private theorem pos2Step :
    PWWideStep false 1848 (PWWidePosMasks 2) PWData10_2.1
      PWData10_3.2.1 PWData10_2.2.1 := by
  refine finish (n := 1) (by decide +kernel) ?_
  exact pos2_0

private def neg2 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 2) PWData10_2.1
      PWData10_3.2.2 PWData10_2.2.2 j

private theorem neg2_0 : Span neg2 0 1 := by
  apply batch; unfold neg2 PWWideBlock; decide +kernel

private theorem neg2Step :
    PWWideStep true 8280 (PWWideNegMasks 2) PWData10_2.1
      PWData10_3.2.2 PWData10_2.2.2 := by
  refine finish (n := 1) (by decide +kernel) ?_
  exact neg2_0

private def pos3 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 3) PWData10_3.1
      PWData10_4.2.1 PWData10_3.2.1 j

private theorem pos3_0 : Span pos3 0 3 := by
  apply batch; unfold pos3 PWWideBlock; decide +kernel

private theorem pos3Step :
    PWWideStep false 1848 (PWWidePosMasks 3) PWData10_3.1
      PWData10_4.2.1 PWData10_3.2.1 := by
  refine finish (n := 3) (by decide +kernel) ?_
  exact pos3_0

private def neg3 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 3) PWData10_3.1
      PWData10_4.2.2 PWData10_3.2.2 j

private theorem neg3_0 : Span neg3 0 3 := by
  apply batch; unfold neg3 PWWideBlock; decide +kernel

private theorem neg3Step :
    PWWideStep true 8280 (PWWideNegMasks 3) PWData10_3.1
      PWData10_4.2.2 PWData10_3.2.2 := by
  refine finish (n := 3) (by decide +kernel) ?_
  exact neg3_0

private def pos4 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 4) PWData10_4.1
      PWData10_5.2.1 PWData10_4.2.1 j

private theorem pos4_0 : Span pos4 0 7 := by
  iterate 1 (all_goals apply bisect)
  all_goals (apply batch; unfold pos4 PWWideBlock; decide +kernel)

private theorem pos4Step :
    PWWideStep false 1848 (PWWidePosMasks 4) PWData10_4.1
      PWData10_5.2.1 PWData10_4.2.1 := by
  refine finish (n := 7) (by decide +kernel) ?_
  exact pos4_0

private def neg4 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 4) PWData10_4.1
      PWData10_5.2.2 PWData10_4.2.2 j

private theorem neg4_0 : Span neg4 0 7 := by
  iterate 1 (all_goals apply bisect)
  all_goals (apply batch; unfold neg4 PWWideBlock; decide +kernel)

private theorem neg4Step :
    PWWideStep true 8280 (PWWideNegMasks 4) PWData10_4.1
      PWData10_5.2.2 PWData10_4.2.2 := by
  refine finish (n := 7) (by decide +kernel) ?_
  exact neg4_0

private def pos5 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 5) PWData10_5.1
      PWData10_6.2.1 PWData10_5.2.1 j

private theorem pos5_0 : Span pos5 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos5 PWWideBlock; decide +kernel)

private theorem pos5_16 : Span pos5 16 22 := by
  iterate 1 (all_goals apply bisect)
  all_goals (apply batch; unfold pos5 PWWideBlock; decide +kernel)

private theorem pos5Step :
    PWWideStep false 1848 (PWWidePosMasks 5) PWData10_5.1
      PWData10_6.2.1 PWData10_5.2.1 := by
  refine finish (n := 22) (by decide +kernel) ?_
  exact (glue pos5_0 pos5_16)

private def neg5 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 5) PWData10_5.1
      PWData10_6.2.2 PWData10_5.2.2 j

private theorem neg5_0 : Span neg5 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg5 PWWideBlock; decide +kernel)

private theorem neg5_16 : Span neg5 16 22 := by
  iterate 1 (all_goals apply bisect)
  all_goals (apply batch; unfold neg5 PWWideBlock; decide +kernel)

private theorem neg5Step :
    PWWideStep true 8280 (PWWideNegMasks 5) PWData10_5.1
      PWData10_6.2.2 PWData10_5.2.2 := by
  refine finish (n := 22) (by decide +kernel) ?_
  exact (glue neg5_0 neg5_16)

private def pos6 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 6) PWData10_6.1
      PWData10_7.2.1 PWData10_6.2.1 j

private theorem pos6_0 : Span pos6 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos6 PWWideBlock; decide +kernel)

private theorem pos6_16 : Span pos6 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos6 PWWideBlock; decide +kernel)

private theorem pos6_32 : Span pos6 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos6 PWWideBlock; decide +kernel)

private theorem pos6_48 : Span pos6 48 52 := by
  apply batch; unfold pos6 PWWideBlock; decide +kernel

private theorem pos6Step :
    PWWideStep false 1848 (PWWidePosMasks 6) PWData10_6.1
      PWData10_7.2.1 PWData10_6.2.1 := by
  refine finish (n := 52) (by decide +kernel) ?_
  exact (glue (glue pos6_0 pos6_16)
    (glue pos6_32 pos6_48))

private def neg6 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 6) PWData10_6.1
      PWData10_7.2.2 PWData10_6.2.2 j

private theorem neg6_0 : Span neg6 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg6 PWWideBlock; decide +kernel)

private theorem neg6_16 : Span neg6 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg6 PWWideBlock; decide +kernel)

private theorem neg6_32 : Span neg6 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg6 PWWideBlock; decide +kernel)

private theorem neg6_48 : Span neg6 48 52 := by
  apply batch; unfold neg6 PWWideBlock; decide +kernel

private theorem neg6Step :
    PWWideStep true 8280 (PWWideNegMasks 6) PWData10_6.1
      PWData10_7.2.2 PWData10_6.2.2 := by
  refine finish (n := 52) (by decide +kernel) ?_
  exact (glue (glue neg6_0 neg6_16)
    (glue neg6_32 neg6_48))

private def pos7 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 7) PWData10_7.1
      PWData10_8.2.1 PWData10_7.2.1 j

private theorem pos7_0 : Span pos7 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos7 PWWideBlock; decide +kernel)

private theorem pos7_16 : Span pos7 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos7 PWWideBlock; decide +kernel)

private theorem pos7_32 : Span pos7 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos7 PWWideBlock; decide +kernel)

private theorem pos7_48 : Span pos7 48 64 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos7 PWWideBlock; decide +kernel)

private theorem pos7_64 : Span pos7 64 80 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos7 PWWideBlock; decide +kernel)

private theorem pos7_80 : Span pos7 80 92 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos7 PWWideBlock; decide +kernel)

private theorem pos7Step :
    PWWideStep false 1848 (PWWidePosMasks 7) PWData10_7.1
      PWData10_8.2.1 PWData10_7.2.1 := by
  refine finish (n := 92) (by decide +kernel) ?_
  exact (glue (glue pos7_0 (glue pos7_16 pos7_32))
    (glue pos7_48 (glue pos7_64 pos7_80)))

private def neg7 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 7) PWData10_7.1
      PWData10_8.2.2 PWData10_7.2.2 j

private theorem neg7_0 : Span neg7 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg7 PWWideBlock; decide +kernel)

private theorem neg7_16 : Span neg7 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg7 PWWideBlock; decide +kernel)

private theorem neg7_32 : Span neg7 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg7 PWWideBlock; decide +kernel)

private theorem neg7_48 : Span neg7 48 64 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg7 PWWideBlock; decide +kernel)

private theorem neg7_64 : Span neg7 64 80 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg7 PWWideBlock; decide +kernel)

private theorem neg7_80 : Span neg7 80 92 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg7 PWWideBlock; decide +kernel)

private theorem neg7Step :
    PWWideStep true 8280 (PWWideNegMasks 7) PWData10_7.1
      PWData10_8.2.2 PWData10_7.2.2 := by
  refine finish (n := 92) (by decide +kernel) ?_
  exact (glue (glue neg7_0 (glue neg7_16 neg7_32))
    (glue neg7_48 (glue neg7_64 neg7_80)))

/-- Check each block against the decoded parent rows, including row zero
and every final short block. Combine the intervals in coordinate order. -/
theorem S_wide_a_v1 : T_wide_a :=
  ⟨⟨pos0Step, neg0Step⟩,
   ⟨pos1Step, neg1Step⟩,
   ⟨pos2Step, neg2Step⟩,
   ⟨pos3Step, neg3Step⟩,
   ⟨pos4Step, neg4Step⟩,
   ⟨pos5Step, neg5Step⟩,
   ⟨pos6Step, neg6Step⟩,
   ⟨pos7Step, neg7Step⟩⟩

end ProtectiveWithdrawal.Cards
