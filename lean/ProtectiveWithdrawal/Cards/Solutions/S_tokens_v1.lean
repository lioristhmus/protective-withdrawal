module

public import ProtectiveWithdrawal.Cards.Theorems.T_tokens
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {ι : Type}

-- The tie rule is fixed on the remaining quotas and the current roster.
private noncomputable def pickToken (q : ι → ℕ) (a : ι → Bool) : Option ι := by
  classical
  exact if h : ∃ i, a i = true ∧ 0 < q i then some h.choose else none

private lemma picked (q : ι → ℕ) (a : ι → Bool) (i : ι)
    (h : pickToken q a = some i) : a i = true ∧ 0 < q i := by
  unfold pickToken at h
  split at h
  · rename_i hex
    exact Option.some.inj h ▸ hex.choose_spec
  · contradiction

private lemma busy (q : ι → ℕ) (a : ι → Bool) (i : ι)
    (ha : a i = true) (hq : 0 < q i) : pickToken q a ≠ none := by
  have hex : ∃ j, a j = true ∧ 0 < q j := ⟨i, ha, hq⟩
  simp [pickToken, hex]

variable [DecidableEq ι]

private noncomputable def afterDay (q : ι → ℕ) (a : ι → Bool) (i : ι) : ℕ :=
  q i - (if pickToken q a = some i then 1 else 0)

private lemma balance (q : ι → ℕ) (a : ι → Bool) (i : ι) :
    afterDay q a i + (if pickToken q a = some i then 1 else 0) = q i := by
  unfold afterDay
  split
  · rename_i h
    exact Nat.sub_add_cancel (picked q a i h).2
  · simp

private noncomputable def tokenPlan (q : ι → ℕ) (a : ℕ → ι → Bool) : ℕ → Option ι
  | 0 => pickToken q (a 0)
  | t + 1 => tokenPlan (afterDay q (a 0)) (fun s => a (s + 1)) t

private lemma causalPlan (q : ι → ℕ) (a a' : ℕ → ι → Bool) (t : ℕ)
    (h : ∀ s ≤ t, a s = a' s) : tokenPlan q a t = tokenPlan q a' t := by
  induction t generalizing q a a' with
  | zero => rw [tokenPlan, tokenPlan, h 0 le_rfl]
  | succ t ih =>
    rw [tokenPlan, tokenPlan, h 0 (Nat.zero_le _)]
    exact ih _ _ _ fun s hs => h (s + 1) (Nat.succ_le_succ hs)

variable [Fintype ι]

private lemma totalBalance (q : ι → ℕ) (a : ι → Bool) :
    (∑ i, afterDay q a i) + (if pickToken q a = none then 0 else 1) = ∑ i, q i := by
  have h : (∑ i, if pickToken q a = some i then 1 else 0) =
      (if pickToken q a = none then 0 else 1) := by
    cases pickToken q a with
    | none => simp
    | some j => simp
  rw [← h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => balance q a i

omit [DecidableEq ι] in
private lemma quotaLe (q : ι → ℕ) (i : ι) : q i ≤ ∑ j, q j :=
  Finset.single_le_sum (f := q) (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i)

-- For a positive residual quota, every eligible day removed from the
-- horizon also removes one unit from the total, possibly of another type.
private lemma fillPlan (q : ι → ℕ) (a : ℕ → ι → Bool) (T : ℕ) (i : ι)
    (h : 0 < q i → (∑ j, q j) ≤ ∑ t ∈ Finset.range T, if a t i then 1 else 0) :
    (∑ t ∈ Finset.range T, if tokenPlan q a t = some i then 1 else 0) = q i := by
  induction T generalizing q a with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty] at h ⊢
    have := quotaLe q i
    omega
  | succ T ih =>
    have htail : 0 < afterDay q (a 0) i → (∑ j, afterDay q (a 0) j) ≤
        ∑ t ∈ Finset.range T, if a (t + 1) i then 1 else 0 := by
      intro hi
      have hq : 0 < q i := by have := balance q (a 0) i; omega
      specialize h hq
      rw [Finset.sum_range_succ'] at h
      have hb := totalBalance q (a 0)
      by_cases ha : a 0 i = true
      · rw [ite_eq_left ha] at h
        rw [ite_eq_right (busy q (a 0) i ha hq)] at hb
        omega
      · rw [ite_eq_right ha] at h
        omega
    rw [Finset.sum_range_succ']
    have hcount := ih (afterDay q (a 0)) (fun s => a (s + 1)) htail
    exact (congrArg (fun r => r + (if pickToken q (a 0) = some i then 1 else 0))
      hcount).trans (balance q (a 0) i)

private lemma chosenPlan (q : ι → ℕ) (a : ℕ → ι → Bool) (t : ℕ) (i : ι)
    (h : tokenPlan q a t = some i) :
    a t i = true ∧ 0 < q i ∧ ((∑ j, q j) ≤ 1 → ∀ s < t, a s i ≠ true) := by
  induction t generalizing q a with
  | zero =>
    obtain ⟨ha, hq⟩ := picked q (a 0) i h
    exact ⟨ha, hq, fun _ s hs => (Nat.not_lt_zero s hs).elim⟩
  | succ t ih =>
    rw [tokenPlan] at h
    obtain ⟨ha, hi, hfirst⟩ := ih (afterDay q (a 0)) (fun s => a (s + 1)) h
    have hq : 0 < q i := by have := balance q (a 0) i; omega
    refine ⟨ha, hq, ?_⟩
    intro hsmall s hs
    have hb := totalBalance q (a 0)
    cases s with
    | zero =>
      intro he
      rw [ite_eq_right (busy q (a 0) i he hq)] at hb
      have := quotaLe (afterDay q (a 0)) i
      omega
    | succ s => exact hfirst (by omega) s (Nat.lt_of_succ_lt_succ hs)

variable {n : ℕ}

private def reportToken : Option (Fin n ⊕ Fin n) → Option (Fin n) × Option (Fin n)
  | none => (none, none)
  | some (.inl i) => (some i, none)
  | some (.inr i) => (none, some i)

private lemma reportExclusive (x : Option (Fin n ⊕ Fin n)) :
    (reportToken x).1 = none ∨ (reportToken x).2 = none := by
  rcases x with _ | (j | j) <;> simp [reportToken]

private lemma reportLeft (x : Option (Fin n ⊕ Fin n)) (i : Fin n) :
    (reportToken x).1 = some i ↔ x = some (.inl i) := by
  rcases x with _ | (j | j) <;> simp [reportToken]

private lemma reportRight (x : Option (Fin n ⊕ Fin n)) (i : Fin n) :
    (reportToken x).2 = some i ↔ x = some (.inr i) := by
  rcases x with _ | (j | j) <;> simp [reportToken]

/-- Use separate quota indices for marks and doubles. A unit is spent
whenever any eligible quota is positive. Induction on the number of
days gives exact counts, and a lone unit cannot skip an eligible day. -/
theorem S_tokens_v1 : T_tokens := by
  unfold T_tokens
  intro n T b mark
  let q : Fin n ⊕ Fin n → ℕ := Sum.elim (fun _ => if mark then 1 else 0) b
  let a (e : ℕ → Finset (Fin n)) (t : ℕ) (x : Fin n ⊕ Fin n) : Bool :=
    decide (Sum.elim id id x ∈ e t)
  have total : (∑ x, q x) = (∑ i, b i) + (if mark then n else 0) := by
    cases mark <;> simp [q, Fintype.sum_sum_type, Nat.add_comm]
  refine ⟨fun e t => reportToken (tokenPlan q (a e) t), ?_, ?_⟩
  · intro e e' t h
    apply congrArg reportToken
    apply causalPlan
    intro s hs
    funext x
    simp only [a, h s hs]
  intro e he
  have count (x : Fin n ⊕ Fin n) :
      (∑ t ∈ Finset.range T, if tokenPlan q (a e) t = some x then 1 else 0) = q x := by
    apply fillPlan
    intro _
    rw [total]
    simpa only [a, decide_eq_true_eq] using he (Sum.elim id id x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t _
    refine ⟨?_, ?_, ?_⟩
    · exact reportExclusive (tokenPlan q (a e) t)
    · intro i hi
      exact of_decide_eq_true (chosenPlan q (a e) t (.inl i) ((reportLeft _ i).mp hi)).1
    · intro i hi
      exact of_decide_eq_true (chosenPlan q (a e) t (.inr i) ((reportRight _ i).mp hi)).1
  · intro i
    simp only [reportLeft]
    exact count (.inl i)
  · intro i
    simp only [reportRight]
    exact count (.inr i)
  · intro hm hb t _ i hi s hs hmem
    have small : (∑ x, q x) ≤ 1 := by simpa [total, hm] using hb
    exact (chosenPlan q (a e) t (.inr i) ((reportRight _ i).mp hi)).2.2 small s hs
      (decide_eq_true hmem)

end ProtectiveWithdrawal.Cards
