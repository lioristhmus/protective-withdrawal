module

public import ProtectiveWithdrawal.Cards.Theorems.T_rank_depth

@[expose] public section

namespace ProtectiveWithdrawal.Cards

set_option Elab.async false
set_option maxHeartbeats 18000000

private lemma rootReplies :
    (PWReplies.all fun w => match PWPlay 0 (PWBump 4 :: w) with
      | none => true
      | some y => PWEarlier PWBook 13 y) = true := by
  decide +kernel

private def low (e : ℕ) : Bool :=
  decide (1 < (e >>> 78)) || ((e >>> 75) &&& 7) == 0

private def chunk (t : PWTable) (s n : ℕ) : Prop :=
  ∀ i, s ≤ i → i < s + 32 * 2 ^ n → low (t.1 i) = true

private lemma base {t : PWTable} {s : ℕ}
    (h : ((List.range 32).all fun j => low (t.1 (s + j))) = true) :
    chunk t s 0 := by
  intro i lo hi
  change i < s + 32 at hi
  have hm : i - s ∈ List.range 32 := List.mem_range.mpr (by omega)
  have hv : low (t.1 (s + (i - s))) = true := List.all_eq_true.mp h _ hm
  rwa [Nat.add_sub_of_le lo] at hv

private lemma join {t : PWTable} {s n : ℕ}
    (a : chunk t s n) (b : chunk t (s + 32 * 2 ^ n) n) :
    chunk t s (n + 1) := by
  intro i lo hi
  by_cases h : i < s + 32 * 2 ^ n
  · exact a i lo h
  · rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two, ← Nat.add_assoc] at hi
    exact b i (Nat.le_of_not_gt h) hi

private lemma impliesZero (e : ℕ) (hl : low e = true) (hr : (e >>> 78) ≤ 1) :
    ((e >>> 75) &&& 7) = 0 := by
  simp only [low, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
  exact hl.resolve_left (Nat.not_lt.mpr hr)

private lemma block0 : chunk PWBook 0 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block1024 : chunk PWBook 1024 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block2048 : chunk PWBook 2048 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block3072 : chunk PWBook 3072 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block4096 : chunk PWBook 4096 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block5120 : chunk PWBook 5120 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block6144 : chunk PWBook 6144 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block7168 : chunk PWBook 7168 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block8192 : chunk PWBook 8192 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block9216 : chunk PWBook 9216 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block10240 : chunk PWBook 10240 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block11264 : chunk PWBook 11264 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block12288 : chunk PWBook 12288 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block13312 : chunk PWBook 13312 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block14336 : chunk PWBook 14336 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private lemma block15360 : chunk PWBook 15360 5 := by
  iterate 5 (all_goals apply join)
  all_goals (apply base; decide +kernel)

/-- Replay the stored replies and join the tests of the low ranks in
blocks of 1024 slots, discarding the final three padding slots. -/
theorem S_rank_depth_v1 : T_rank_depth := by
  have h : chunk PWBook 0 9 := by
    iterate 4 (all_goals apply join)
    · exact block0
    · exact block1024
    · exact block2048
    · exact block3072
    · exact block4096
    · exact block5120
    · exact block6144
    · exact block7168
    · exact block8192
    · exact block9216
    · exact block10240
    · exact block11264
    · exact block12288
    · exact block13312
    · exact block14336
    · exact block15360
  refine ⟨rootReplies, fun i hi => impliesZero _ (h i (Nat.zero_le i) ?_)⟩
  change i < 16384
  omega

end ProtectiveWithdrawal.Cards
