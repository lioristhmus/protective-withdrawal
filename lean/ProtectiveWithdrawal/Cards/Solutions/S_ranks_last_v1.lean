module

public import ProtectiveWithdrawal.Cards.Theorems.T_ranks_last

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

private theorem part8192 : chunk PWBook PWReplies 8192 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part8704 : chunk PWBook PWReplies 8704 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part9216 : chunk PWBook PWReplies 9216 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part9728 : chunk PWBook PWReplies 9728 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part10240 : chunk PWBook PWReplies 10240 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part10752 : chunk PWBook PWReplies 10752 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part11264 : chunk PWBook PWReplies 11264 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part11776 : chunk PWBook PWReplies 11776 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part12288 : chunk PWBook PWReplies 12288 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part12800 : chunk PWBook PWReplies 12800 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part13312 : chunk PWBook PWReplies 13312 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part13824 : chunk PWBook PWReplies 13824 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part14336 : chunk PWBook PWReplies 14336 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part14848 : chunk PWBook PWReplies 14848 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part15360 : chunk PWBook PWReplies 15360 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part15872 : chunk PWBook PWReplies 15872 4 := by
  iterate 4 (all_goals apply join)
  all_goals (apply base; decide +kernel)

/-- Reduce blocks of 32 slots in the kernel and join adjacent intervals. -/
theorem S_ranks_last_v1 : T_ranks_last := by
  have h : chunk PWBook PWReplies 8192 8 := by
    iterate 4 (all_goals apply join)
    · exact part8192
    · exact part8704
    · exact part9216
    · exact part9728
    · exact part10240
    · exact part10752
    · exact part11264
    · exact part11776
    · exact part12288
    · exact part12800
    · exact part13312
    · exact part13824
    · exact part14336
    · exact part14848
    · exact part15360
    · exact part15872
  exact h

end ProtectiveWithdrawal.Cards
