module

public import ProtectiveWithdrawal.Cards.Theorems.T_wide_c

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

private def pos9 (j : ℕ) : Prop :=
  PWWideBlock false 1848 (PWWidePosMasks 9) PWData10_9.1
      PWData10_10.2.1 PWData10_9.2.1 j

private theorem pos9_0 : Span pos9 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos9 PWWideBlock; decide +kernel)

private theorem pos9_16 : Span pos9 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos9 PWWideBlock; decide +kernel)

private theorem pos9_32 : Span pos9 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos9 PWWideBlock; decide +kernel)

private theorem pos9_48 : Span pos9 48 64 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos9 PWWideBlock; decide +kernel)

private theorem pos9_64 : Span pos9 64 80 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos9 PWWideBlock; decide +kernel)

private theorem pos9_80 : Span pos9 80 96 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos9 PWWideBlock; decide +kernel)

private theorem pos9_96 : Span pos9 96 112 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos9 PWWideBlock; decide +kernel)

private theorem pos9_112 : Span pos9 112 128 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos9 PWWideBlock; decide +kernel)

private theorem pos9_128 : Span pos9 128 144 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos9 PWWideBlock; decide +kernel)

private theorem pos9_144 : Span pos9 144 160 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos9 PWWideBlock; decide +kernel)

private theorem pos9_160 : Span pos9 160 176 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos9 PWWideBlock; decide +kernel)

private theorem pos9_176 : Span pos9 176 192 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold pos9 PWWideBlock; decide +kernel)

private theorem pos9_192 : Span pos9 192 193 := by
  apply batch; unfold pos9 PWWideBlock; decide +kernel

private theorem pos9Step :
    PWWideStep false 1848 (PWWidePosMasks 9) PWData10_9.1
      PWData10_10.2.1 PWData10_9.2.1 := by
  refine finish (n := 193) (by decide +kernel) ?_
  exact (glue (glue (glue pos9_0 (glue pos9_16 pos9_32))
    (glue pos9_48 (glue pos9_64 pos9_80)))
    (glue (glue pos9_96 (glue pos9_112 pos9_128))
    (glue (glue pos9_144 pos9_160)
    (glue pos9_176 pos9_192))))

private def neg9 (j : ℕ) : Prop :=
  PWWideBlock true 8280 (PWWideNegMasks 9) PWData10_9.1
      PWData10_10.2.2 PWData10_9.2.2 j

private theorem neg9_0 : Span neg9 0 16 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg9 PWWideBlock; decide +kernel)

private theorem neg9_16 : Span neg9 16 32 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg9 PWWideBlock; decide +kernel)

private theorem neg9_32 : Span neg9 32 48 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg9 PWWideBlock; decide +kernel)

private theorem neg9_48 : Span neg9 48 64 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg9 PWWideBlock; decide +kernel)

private theorem neg9_64 : Span neg9 64 80 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg9 PWWideBlock; decide +kernel)

private theorem neg9_80 : Span neg9 80 96 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg9 PWWideBlock; decide +kernel)

private theorem neg9_96 : Span neg9 96 112 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg9 PWWideBlock; decide +kernel)

private theorem neg9_112 : Span neg9 112 128 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg9 PWWideBlock; decide +kernel)

private theorem neg9_128 : Span neg9 128 144 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg9 PWWideBlock; decide +kernel)

private theorem neg9_144 : Span neg9 144 160 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg9 PWWideBlock; decide +kernel)

private theorem neg9_160 : Span neg9 160 176 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg9 PWWideBlock; decide +kernel)

private theorem neg9_176 : Span neg9 176 192 := by
  iterate 2 (all_goals apply bisect)
  all_goals (apply batch; unfold neg9 PWWideBlock; decide +kernel)

private theorem neg9_192 : Span neg9 192 193 := by
  apply batch; unfold neg9 PWWideBlock; decide +kernel

private theorem neg9Step :
    PWWideStep true 8280 (PWWideNegMasks 9) PWData10_9.1
      PWData10_10.2.2 PWData10_9.2.2 := by
  refine finish (n := 193) (by decide +kernel) ?_
  exact (glue (glue (glue neg9_0 (glue neg9_16 neg9_32))
    (glue neg9_48 (glue neg9_64 neg9_80)))
    (glue (glue neg9_96 (glue neg9_112 neg9_128))
    (glue (glue neg9_144 neg9_160)
    (glue neg9_176 neg9_192))))

/-- Check each block against the decoded parent rows, including row zero
and every final short block. Combine the intervals in coordinate order. -/
theorem S_wide_c_v1 : T_wide_c :=
  ⟨pos9Step, neg9Step⟩

end ProtectiveWithdrawal.Cards
