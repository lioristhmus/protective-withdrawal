module

public import ProtectiveWithdrawal.Cards.Theorems.T_uniform_blocks
public import ProtectiveWithdrawal.Cards.Theorems.T_shift_freq
public import ProtectiveWithdrawal.Cards.Theorems.T_low_dates
public import ProtectiveWithdrawal.Cards.Theorems.T_block_policy
public import ProtectiveWithdrawal.Cards.Theorems.T_block_queue
public import ProtectiveWithdrawal.Cards.Theorems.T_realize
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- The excess of (k+1)T over nLm is Lm. Choose m once, before any play.
private lemma shiftSurplus {k L m W : ℕ} {B : ℝ} (hL : 1 ≤ L)
    (large : let n : ℝ := (2 * k + 1 : ℕ)
             n * n + (n - 1) * B < m)
    (freq : let n : ℝ := (2 * k + 1 : ℕ)
            ((k + 1 : ℕ) : ℝ) * ↑(2 * L * m) ≤ n * W + (n - 1) * B) :
    L * m + (2 * k + 1) < W := by
  have slack : (m : ℝ) ≤ (L : ℝ) * m := by
    exact_mod_cast (show m ≤ L * m from Nat.le_mul_of_pos_left _ hL)
  apply (Nat.cast_lt (α := ℝ)).mp
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) (2 * k + 1))
  dsimp only at large freq
  push_cast at large freq ⊢
  linarith only [freq, large, slack]

-- When k = 1 remove every low date, even those on which i is off duty.
private lemma enoughEligible {k L m : ℕ} (hL : 1 ≤ L) (hcase : 2 ≤ k ∨ 2 ≤ L)
    (low : Finset ℕ) (sub : low ⊆ Finset.range (2 * L * m)) (size : low.card = m)
    (e : ℕ → PWReader k) (i : PWReader k)
    (hw : L * m + (2 * k + 1) <
      ∑ u ∈ Finset.range (2 * L * m), if i ∈ PWActive (e u) then 1 else 0) :
    m + (2 * k + 1) ≤ ∑ u ∈ Finset.range (2 * L * m),
      if i ∈ PWActive (e u) ∧ (2 ≤ k ∨ u ∉ low) then 1 else 0 := by
  by_cases hk : 2 ≤ k
  · simp only [hk, true_or, and_true]
    exact le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left m hL) _) hw.le
  have h2 := Nat.mul_le_mul_right m (hcase.resolve_left hk)
  let I := Finset.range (2 * L * m)
  have loss : (∑ u ∈ I, if u ∈ low then 1 else 0) = m := by
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr sub, size]
  have cut : (∑ u ∈ I, if i ∈ PWActive (e u) then 1 else 0) ≤
      (∑ u ∈ I, if i ∈ PWActive (e u) ∧ (2 ≤ k ∨ u ∉ low) then 1 else 0) + m := by
    rw [← loss, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases h : u ∈ low <;> by_cases hs : i ∈ PWActive (e u) <;> simp [h, hs]
  dsimp only [I] at cut
  omega

private lemma prefix_mono (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    PWSum f a ≤ PWSum f b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma prefix_step (f : ℕ → ℕ) (T j : ℕ) :
    PWSum f ((j + 1) * T) =
      PWSum f (j * T) + ∑ u ∈ Finset.range T, f (j * T + u) := by
  rw [Nat.succ_mul, PWSum, Finset.sum_range_add]
  rfl

/-- A deficit at one boundary cannot disappear at any later boundary,
since each service block has at most the previous block's arrivals. -/
private lemma rewind {T : ℕ} {R H : ℕ → ℕ}
    (cap : ∀ j, (∑ u ∈ Finset.range T, H ((j + 1) * T + u)) ≤
      ∑ u ∈ Finset.range T, R (j * T + u)) {j b : ℕ} (h : j ≤ b) :
    PWSum R (b * T) ≤ PWSum H ((b + 1) * T) →
    PWSum R (j * T) ≤ PWSum H ((j + 1) * T) := by
  induction b, h using Nat.le_induction with
  | base => exact id
  | succ b _ ih =>
    intro last
    apply ih
    rw [prefix_step R T b, prefix_step H T (b + 1)] at last
    exact Nat.le_of_add_le_add_right (last.trans (Nat.add_le_add_left (cap b) _))

/-- Extend a play with no further refusals from the target boundary on.
The common deadline on the extension supplies a terminal boundary for
rewinding. Causality transfers the shorter deadline to the original play. -/
private lemma quickReturns {k g L D T : ℕ} {B rate : ℝ}
    {A : PWReader k → Finset (PWReader k)} {q : PWTaskPolicy k}
    (ht : 0 < T) (hq : PWSchedule 2 g (some L) A B rate (PWExact D) q)
    (a : PWStream k) (ha : PWLegal g Finset.univ a)
    (i : PWReader k)
    (cap : ∀ s, PWLegal L Finset.univ s → ∀ j : ℕ,
      (∑ u ∈ Finset.range T, (q a s ((j + 1) * T + u)).back i) ≤
        ∑ u ∈ Finset.range T, PWReturned s i (j * T + u))
    (r : PWStream k) (hr : PWLegal L Finset.univ r) (ho : PWOffered r (q a r)) :
    PWExact (2 * T - 1) (PWReturned r i) (fun t => (q a r t).back i) := by
  have boundary (j : ℕ) :
      PWSum (PWReturned r i) (j * T) ≤
        PWSum (fun t => (q a r t).back i) ((j + 1) * T) := by
    let c := (j + 1) * T
    let s : PWStream k := fun t => if t < c then r t else none
    have before (t : ℕ) (h : t < c) : s t = r t := ite_eq_left h
    have active (t : ℕ) (h : s t ≠ none) : t < c := by
      by_contra e
      exact h (ite_eq_right e)
    have eq (t : ℕ) (h : t < c) : q a s t = q a r t :=
      hq.1 a a s r t (fun _ _ => rfl) (fun u hu => before u (hu.trans h))
    have hs : PWLegal L Finset.univ s := by
      refine ⟨fun _ _ _ => Finset.mem_univ _, ?_⟩
      intro u v huv hu hv
      exact hr.2 u v huv ((before u (active u hu)) ▸ hu) ((before v (active v hv)) ▸ hv)
    have os : PWOffered s (q a s) := by
      intro t l e
      have h := active t (by simp [e])
      rw [eq t h]
      exact ho t l ((before t h).symm.trans e)
    let R := PWReturned s i
    let H := fun t => (q a s t).back i
    let b := c + D
    have hj : j * T ≤ c := Nat.mul_le_mul_right _ (Nat.le_succ j)
    have hbc : c ≤ b * T := (Nat.le_add_right c D).trans (Nat.le_mul_of_pos_right _ ht)
    have flat : PWSum R c = PWSum R (b * T) := by
      refine Finset.sum_subset (Finset.range_mono hbc) ?_
      intro t _ h
      simp [R, PWReturned, s, show ¬ t < c from fun e => h (Finset.mem_range.mpr e)]
    have done : PWSum R (b * T) ≤ PWSum H ((b + 1) * T) := by
      rw [← flat]
      apply (((hq.2 a s ha hs os).2.2.2 i).1.2 c).trans
      exact prefix_mono H ((Nat.le_succ b).trans (Nat.le_mul_of_pos_right _ ht))
    have jb : j ≤ b :=
      (Nat.le_mul_of_pos_right j ht).trans (hj.trans (Nat.le_add_right c D))
    calc
      PWSum (PWReturned r i) (j * T) = PWSum R (j * T) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        simp only [R, PWReturned, before u ((Finset.mem_range.mp hu).trans_le hj)]
      _ ≤ PWSum H c := rewind (R := R) (H := H) (T := T) (cap s hs) jb done
      _ = PWSum (fun t => (q a r t).back i) c := by
        refine Finset.sum_congr rfl fun u hu => ?_
        exact congrArg (fun d : PWDay k => d.back i) (eq u (Finset.mem_range.mp hu))
  refine ⟨((hq.2 a r ha hr ho).2.2.2 i).1.1, ?_⟩
  rintro (_ | t)
  · exact Nat.zero_le _
  let j := t / T
  have left : j * T ≤ t := Nat.div_mul_le_self t T
  have right : t < (j + 1) * T := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ t ht
  refine (prefix_mono (PWReturned r i) right).trans ((boundary (j + 1)).trans ?_)
  apply prefix_mono
  rw [Nat.succ_mul, Nat.succ_mul]
  omega

/-- Keep the feasible roster, mark a personal service in every block and
use the block bounds for both queues before removing unused reservations. -/
theorem S_uniform_blocks_v1 (shifts : T_shift_freq) (dates : T_low_dates)
    (staff : T_block_policy) (queues : T_block_queue) (realize : T_realize) :
    T_uniform_blocks := by
  intro k L B hk hL hcase
  let n := 2 * k + 1
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 ((n : ℝ) * n + (n - 1 : ℝ) * B))
  have hm1 : 1 ≤ m := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_left _ _) hm)
  have large : (n : ℝ) * n + (n - 1 : ℝ) * B < m :=
    lt_of_le_of_lt (le_max_right _ _) hm
  let T := 2 * L * m
  let D := (4 * m + n + 1) * T
  have ht : 0 < T := Nat.mul_pos (Nat.mul_pos (by decide) hL) hm1
  have hd : 2 * T ≤ D := Nat.mul_le_mul_right T (by dsimp [n]; omega : 2 ≤ 4 * m + n + 1)
  have hd1 : 1 ≤ D := by omega
  have slack : (m : ℝ) ≤ (L : ℝ) * m := by
    exact_mod_cast (show m ≤ L * m from Nat.le_mul_of_pos_left _ hL)
  refine ⟨m, hm1, hd1, large.trans_le slack, ?_⟩
  intro g A rate w _hg _ha causal legal h0 hrate
  let low := fun j => (dates.1 k L m rate hk hL hm1 h0 hrate j).choose
  have calendar := fun j => (dates.1 k L m rate hk hL hm1 h0 hrate j).choose_spec
  have eligible (a : PWStream k) (ha : PWLegal g Finset.univ a) (j : ℕ) (i : PWReader k) :
      m + n ≤ ∑ u ∈ Finset.range T,
        if i ∈ PWActive (w a (j * T + u)) ∧ (2 ≤ k ∨ u ∉ low j) then 1 else 0 := by
    obtain ⟨X, hx⟩ := (legal a ha).2
    have freq := ((shifts.1 k hk).2.1 B (w a) X hx i (j * T) T).2
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at freq
    apply enoughEligible (m := m) hL hcase (low j) (calendar j).1 (calendar j).2.1
      (fun u => w a (j * T + u)) i
    exact shiftSurplus (B := B) hL large freq
  obtain ⟨p, pc, plan⟩ := staff k g L m rate true w low hk hL hm1 causal calendar eligible
  have cover : PWSchedule 2 g (some L) A B rate (PWCover D) p := by
    refine ⟨pc, ?_⟩
    intro a r ha hr offered
    obtain ⟨z, day, paired, marked, _⟩ := plan a r ha hr
    have same : (fun t => (p a r t).holder) = w a := funext fun t => (day t).1
    refine ⟨?_, ?_, fun t => (day t).2.1, ?_⟩
    · intro t i hi
      rw [(day t).1]
      exact (legal a ha).1 t i hi
    · rw [same]
      exact (legal a ha).2
    · intro i
      have give (t : ℕ) := ((day t).2.2 i).1
      have intake (t : ℕ) : (p a r t).first i - PWReturned r i t + PWReturned r i t ≤
          (p a r t).own i + 2 * (if z t = some i then 1 else 0) := by
        have ret : PWReturned r i t ≤ (p a r t).first i := by
          unfold PWReturned
          split
          · exact offered t i ‹r t = some i›
          · exact Nat.zero_le _
        rw [Nat.sub_add_cancel ret]
        exact ((day t).2.2 i).2.2.1
      have cov := (queues T m n ht (by dsimp [n]; omega)
        (fun t => (p a r t).first i - PWReturned r i t)
        (fun t => (p a r t).own i) (PWReturned r i) (fun t => (p a r t).back i)
        (fun t => if z t = some i then 1 else 0) intake (fun t => ((day t).2.2 i).2.1)
        (paired i).1 (paired i).2.1 (paired i).2.2).1 (marked rfl i)
      simp only [give, Nat.add_zero]
      exact cov
  obtain ⟨q, hq, same⟩ := realize k 2 g (some L) A B rate D hd1 p cover
  refine ⟨q, hq, ?_⟩
  intro a r ha hr ho
  constructor
  · obtain ⟨_, day, _⟩ := plan a r ha hr
    exact fun t => (same a r t).1.trans (day t).1
  · intro i
    refine quickReturns ht hq a ha i ?_ r hr ho
    intro s hs j
    obtain ⟨_, _, paired, _⟩ := plan a s ha hs
    apply le_trans _ (((paired i).2.1 j).1.le)
    exact Finset.sum_le_sum fun u _ => ((same a s ((j + 1) * T + u)).2.2 i).2.2

end ProtectiveWithdrawal.Cards
