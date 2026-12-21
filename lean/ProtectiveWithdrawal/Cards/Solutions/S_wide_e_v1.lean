module

public import ProtectiveWithdrawal.Cards.Theorems.T_wide_e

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

private def pos11 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 11) PWData10_11.1
      PWData10_12.2.1 PWData10_11.2.1 j

private theorem pos11_0 : Span pos11 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos11 PWWideBlock; decide +kernel)

private theorem pos11_16 : Span pos11 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos11 PWWideBlock; decide +kernel)

private theorem pos11_32 : Span pos11 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos11 PWWideBlock; decide +kernel)

private theorem pos11_48 : Span pos11 48 64 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos11 PWWideBlock; decide +kernel)

private theorem pos11_64 : Span pos11 64 80 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos11 PWWideBlock; decide +kernel)

private theorem pos11_80 : Span pos11 80 96 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos11 PWWideBlock; decide +kernel)

private theorem pos11_96 : Span pos11 96 112 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos11 PWWideBlock; decide +kernel)

private theorem pos11_112 : Span pos11 112 128 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos11 PWWideBlock; decide +kernel)

private theorem pos11_128 : Span pos11 128 144 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos11 PWWideBlock; decide +kernel)

private theorem pos11_144 : Span pos11 144 147 := by
  apply batch; unfold pos11 PWWideBlock; decide +kernel

private theorem pos11Step :
    PWWideStep false 1848 (PWWidePosMasks 11) PWData10_11.1
      PWData10_12.2.1 PWData10_11.2.1 := by
  refine finish (n := 147) (by decide +kernel) ?_
  exact (glue (glue (glue pos11_0 pos11_16)
    (glue pos11_32 (glue pos11_48 pos11_64)))
    (glue (glue pos11_80 pos11_96)
    (glue pos11_112 (glue pos11_128 pos11_144))))

private def neg11 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 11) PWData10_11.1
      PWData10_12.2.2 PWData10_11.2.2 j

private theorem neg11_0 : Span neg11 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg11 PWWideBlock; decide +kernel)

private theorem neg11_16 : Span neg11 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg11 PWWideBlock; decide +kernel)

private theorem neg11_32 : Span neg11 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg11 PWWideBlock; decide +kernel)

private theorem neg11_48 : Span neg11 48 64 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg11 PWWideBlock; decide +kernel)

private theorem neg11_64 : Span neg11 64 80 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg11 PWWideBlock; decide +kernel)

private theorem neg11_80 : Span neg11 80 96 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg11 PWWideBlock; decide +kernel)

private theorem neg11_96 : Span neg11 96 112 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg11 PWWideBlock; decide +kernel)

private theorem neg11_112 : Span neg11 112 128 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg11 PWWideBlock; decide +kernel)

private theorem neg11_128 : Span neg11 128 144 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg11 PWWideBlock; decide +kernel)

private theorem neg11_144 : Span neg11 144 147 := by
  apply batch; unfold neg11 PWWideBlock; decide +kernel

private theorem neg11Step :
    PWWideStep true 8280 (PWWideNegMasks 11) PWData10_11.1
      PWData10_12.2.2 PWData10_11.2.2 := by
  refine finish (n := 147) (by decide +kernel) ?_
  exact (glue (glue (glue neg11_0 neg11_16)
    (glue neg11_32 (glue neg11_48 neg11_64)))
    (glue (glue neg11_80 neg11_96)
    (glue neg11_112 (glue neg11_128 neg11_144))))

private def pos12 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 12) PWData10_12.1
      PWData10_13.2.1 PWData10_12.2.1 j

private theorem pos12_0 : Span pos12 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos12 PWWideBlock; decide +kernel)

private theorem pos12_16 : Span pos12 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos12 PWWideBlock; decide +kernel)

private theorem pos12_32 : Span pos12 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos12 PWWideBlock; decide +kernel)

private theorem pos12_48 : Span pos12 48 64 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos12 PWWideBlock; decide +kernel)

private theorem pos12_64 : Span pos12 64 65 := by
  apply batch; unfold pos12 PWWideBlock; decide +kernel

private theorem pos12Step :
    PWWideStep false 1848 (PWWidePosMasks 12) PWData10_12.1
      PWData10_13.2.1 PWData10_12.2.1 := by
  refine finish (n := 65) (by decide +kernel) ?_
  exact (glue (glue pos12_0 pos12_16)
    (glue pos12_32 (glue pos12_48 pos12_64)))

private def neg12 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 12) PWData10_12.1
      PWData10_13.2.2 PWData10_12.2.2 j

private theorem neg12_0 : Span neg12 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg12 PWWideBlock; decide +kernel)

private theorem neg12_16 : Span neg12 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg12 PWWideBlock; decide +kernel)

private theorem neg12_32 : Span neg12 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg12 PWWideBlock; decide +kernel)

private theorem neg12_48 : Span neg12 48 64 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg12 PWWideBlock; decide +kernel)

private theorem neg12_64 : Span neg12 64 65 := by
  apply batch; unfold neg12 PWWideBlock; decide +kernel

private theorem neg12Step :
    PWWideStep true 8280 (PWWideNegMasks 12) PWData10_12.1
      PWData10_13.2.2 PWData10_12.2.2 := by
  refine finish (n := 65) (by decide +kernel) ?_
  exact (glue (glue neg12_0 neg12_16)
    (glue neg12_32 (glue neg12_48 neg12_64)))

private def pos13 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 13) PWData10_13.1
      PWData10_14.2.1 PWData10_13.2.1 j

private theorem pos13_0 : Span pos13 0 5 := by
  iterate 1 (all_goals apply bisect)
  all_goals (apply batch; unfold pos13 PWWideBlock; decide +kernel)

private theorem pos13Step :
    PWWideStep false 1848 (PWWidePosMasks 13) PWData10_13.1
      PWData10_14.2.1 PWData10_13.2.1 := by
  refine finish (n := 5) (by decide +kernel) ?_
  exact pos13_0

private def neg13 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 13) PWData10_13.1
      PWData10_14.2.2 PWData10_13.2.2 j

private theorem neg13_0 : Span neg13 0 5 := by
  iterate 1 (all_goals apply bisect)
  all_goals (apply batch; unfold neg13 PWWideBlock; decide +kernel)

private theorem neg13Step :
    PWWideStep true 8280 (PWWideNegMasks 13) PWData10_13.1
      PWData10_14.2.2 PWData10_13.2.2 := by
  refine finish (n := 5) (by decide +kernel) ?_
  exact neg13_0

private def pos14 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 14) PWData10_14.1
      [[1, ((((2^1848-1) <<< 1848) + (2^1848-1)) <<< 36) + 3]] PWData10_14.2.1 j

private theorem pos14_0 : Span pos14 0 1 := by
  apply batch; unfold pos14 PWWideBlock; decide +kernel

private theorem pos14Step :
    PWWideStep false 1848 (PWWidePosMasks 14) PWData10_14.1
      [[1, ((((2^1848-1) <<< 1848) + (2^1848-1)) <<< 36) + 3]] PWData10_14.2.1 := by
  refine finish (n := 1) (by decide +kernel) ?_
  exact pos14_0

private def neg14 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 14) PWData10_14.1
      [[((((2^8280-1) <<< 8280) + (2^8280-1)) <<< 36) + 3, 1]] PWData10_14.2.2 j

private theorem neg14_0 : Span neg14 0 1 := by
  apply batch; unfold neg14 PWWideBlock; decide +kernel

private theorem neg14Step :
    PWWideStep true 8280 (PWWideNegMasks 14) PWData10_14.1
      [[((((2^8280-1) <<< 8280) + (2^8280-1)) <<< 36) + 3, 1]] PWData10_14.2.2 := by
  refine finish (n := 1) (by decide +kernel) ?_
  exact neg14_0

/-- Check each block against the decoded parent rows, including row zero
and every final short block. Combine the intervals in coordinate order. -/
theorem S_wide_e_v1 : T_wide_e :=
  ⟨⟨pos11Step, neg11Step⟩,
   ⟨pos12Step, neg12Step⟩,
   ⟨pos13Step, neg13Step⟩,
   ⟨pos14Step, neg14Step⟩⟩

end ProtectiveWithdrawal.Cards
