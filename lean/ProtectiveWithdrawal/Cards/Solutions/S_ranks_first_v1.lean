module

public import ProtectiveWithdrawal.Cards.Theorems.T_ranks_first

@[expose] public section

namespace ProtectiveWithdrawal.Cards

set_option Elab.async false

private def chunk (t : PWTable) (ws : List (List ℕ)) (s n : ℕ) : Prop :=
  ∀ i, s ≤ i → i < s + 32 * 2 ^ n → PWRow t ws i = true

private theorem base {t : PWTable} {ws : List (List ℕ)} {s : ℕ}
    (h : PWRowBatch t ws s 32 = true) : chunk t ws s 0 := by
  intro i lo hi
  change i < s + 32 at hi
  have hm : i - s ∈ List.range 32 := List.mem_range.mpr (by omega)
  have hv : PWRow t ws (s + (i - s)) = true := List.all_eq_true.mp h _ hm
  rwa [Nat.add_sub_of_le lo] at hv

private theorem join {t : PWTable} {ws : List (List ℕ)} {s n : ℕ}
    (a : chunk t ws s n) (b : chunk t ws (s + 32 * 2 ^ n) n) :
    chunk t ws s (n + 1) := by
  intro i lo hi
  by_cases h : i < s + 32 * 2 ^ n
  · exact a i lo h
  · rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two, ← Nat.add_assoc] at hi
    exact b i (Nat.le_of_not_gt h) hi

set_option maxHeartbeats 20000000

private theorem rootOK : PWEarlier PWBook 19 0 = true := by decide +kernel

private theorem part0 : chunk PWBook PWReplies 0 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part512 : chunk PWBook PWReplies 512 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part1024 : chunk PWBook PWReplies 1024 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part1536 : chunk PWBook PWReplies 1536 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part2048 : chunk PWBook PWReplies 2048 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part2560 : chunk PWBook PWReplies 2560 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part3072 : chunk PWBook PWReplies 3072 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part3584 : chunk PWBook PWReplies 3584 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part4096 : chunk PWBook PWReplies 4096 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part4608 : chunk PWBook PWReplies 4608 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part5120 : chunk PWBook PWReplies 5120 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part5632 : chunk PWBook PWReplies 5632 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part6144 : chunk PWBook PWReplies 6144 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part6656 : chunk PWBook PWReplies 6656 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part7168 : chunk PWBook PWReplies 7168 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part7680 : chunk PWBook PWReplies 7680 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

/-- Reduce blocks of 32 slots in the kernel and join adjacent intervals. -/
theorem S_ranks_first_v1 : T_ranks_first := by
  have h : chunk PWBook PWReplies 0 8 := by
    iterate 4 (all_goals apply join)
    · exact part0
    · exact part512
    · exact part1024
    · exact part1536
    · exact part2048
    · exact part2560
    · exact part3072
    · exact part3584
    · exact part4096
    · exact part4608
    · exact part5120
    · exact part5632
    · exact part6144
    · exact part6656
    · exact part7168
    · exact part7680
  exact ⟨rootOK, fun i hi => h i (Nat.zero_le i) hi⟩

end ProtectiveWithdrawal.Cards
