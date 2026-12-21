module

public import ProtectiveWithdrawal.Cards.Theorems.T_second_question
public import ProtectiveWithdrawal.Cards.Theorems.T_day_sum
public import ProtectiveWithdrawal.Cards.Theorems.T_shift_freq
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k D : ℕ}

private lemma fullDemand (w t : ℕ) : PWDemand (w : ℝ) t = w := by
  rw [PWDemand, ← Nat.cast_mul, ← Nat.cast_mul, Nat.floor_natCast, Nat.floor_natCast,
    Nat.succ_mul, Nat.add_sub_cancel_left]

private lemma sumStep (f : ℕ → ℕ) (t : ℕ) : PWSum f (t + 1) = PWSum f t + f t :=
  Finset.sum_range_succ _ _

private lemma sumMono (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : PWSum f a ≤ PWSum f b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => Nat.zero_le _)

private lemma exactAdd {f g u v : ℕ → ℕ} (h : PWExact D f u) (j : PWExact D g v) :
    PWExact D (fun t => f t + g t) (fun t => u t + v t) := by
  constructor
  · intro t
    simp only [PWSum, Finset.sum_add_distrib]
    exact Nat.add_le_add (h.1 t) (j.1 t)
  · intro t
    simp only [PWSum, Finset.sum_add_distrib]
    exact Nat.add_le_add (h.2 t) (j.2 t)

-- First combine both queues for each reader, then sum over all readers.
private lemma allChecks (r : PWStream k) (d : ℕ → PWDay k)
    (hr : PWRefusals none r) (hq : PWQueues (PWExact D) r d) :
    PWExact D (fun t => ∑ i, (d t).first i)
      (fun t => ∑ i, ((d t).own i + (d t).give i + (d t).back i)) := by
  have zero (i : PWReader k) (t : ℕ) : PWReturned r i t = 0 := by
    simp [PWReturned, hr t]
  have each (i : PWReader k) : PWExact D (fun t => (d t).first i)
      (fun t => (d t).own i + (d t).give i + (d t).back i) := by
    simpa only [zero, Nat.sub_zero, Nat.add_zero] using exactAdd (hq i).2 (hq i).1
  constructor
  · intro t
    unfold PWSum
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range t)]
    exact Finset.sum_le_sum fun i _ => (each i).1 t
  · intro t
    unfold PWSum
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (t + D))]
    exact Finset.sum_le_sum fun i _ => (each i).2 t

private lemma prefixBounds (first checks : ℕ → ℕ) (w : ℕ)
    (hf : ∀ t, first t = w) (he : PWExact D first checks) (T : ℕ) :
    PWSum first T = w * T ∧ PWSum checks T ≤ PWSum first T ∧
      PWSum first T - PWSum checks T ≤ w * D := by
  have count (b : ℕ) : PWSum first b = w * b := by
    simp only [PWSum, hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact Nat.mul_comm b w
  refine ⟨count T, (sumMono checks (Nat.le_succ T)).trans (he.1 T), ?_⟩
  rw [count]
  rcases le_total T D with h | h
  · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left w h)
  · have low := he.2 (T - D)
    rw [Nat.sub_add_cancel h, count, Nat.mul_sub] at low
    omega

private lemma slots (day : T_day_sum) (hk : 1 ≤ k) (d : ℕ → PWDay k)
    (hd : ∀ t, PWDayOK 2 (PWDemand (↑(k + 1 : ℕ)) t) (d t)) (T : ℕ) :
    PWSum (fun t => ∑ i, (d t).first i) T +
      PWSum (fun t => ∑ i, ((d t).own i + (d t).give i + (d t).back i)) T +
      PWSum (fun t => ∑ i, ((d t).give i + (d t).back i)) T ≤ 2 * ((k + 1) * T) := by
  induction T with
  | zero => simp [PWSum]
  | succ T ih =>
    rw [sumStep, sumStep, sumStep, Nat.mul_succ (k + 1)]
    have h := day k 2 _ (d T) hk (hd T)
    simp only [Finset.sum_add_distrib] at ih ⊢
    omega

-- One new claim on each shift. The first shift has no previous claim.
private def shift (e : ℕ → PWReader k) (i : PWReader k) (t : ℕ) : ℕ :=
  if i ∈ PWActive (e t) then 1 else 0

private def previous (f : ℕ → ℕ) (t : ℕ) : ℕ :=
  if 0 < PWSum f t then f t else 0

private def work (e : ℕ → PWReader k) (t : ℕ) : PWDay k :=
  (e t, fun i => shift e i t, fun i => previous (shift e i) t, fun _ => 0, fun _ => 0)

private lemma workCausal (p : PWPolicy k) (hp : PWCausal p) :
    PWTaskCausal (fun a _ => work (p a)) := by
  intro a b _ _ t ha _
  have eq (s : ℕ) (hs : s ≤ t) := hp a b s (fun u hu => ha u (hu.trans hs))
  have now (i : PWReader k) : shift (p a) i t = shift (p b) i t := by
    rw [shift, shift, eq t le_rfl]
  have before (i : PWReader k) : PWSum (shift (p a) i) t = PWSum (shift (p b) i) t := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [shift, shift, eq u (Finset.mem_range.mp hu).le]
  simp only [work, previous, now, before, eq t le_rfl]

private lemma workFits (e : ℕ → PWReader k)
    (card : ∀ j : PWReader k, (PWActive j).card = k + 1) (t : ℕ) :
    PWDayOK 2 (PWDemand (↑(k + 1 : ℕ)) t) (work e t) := by
  refine ⟨?_, fun _ _ => 0, fun _ => rfl, ?_, ?_⟩
  · change (∑ i, if i ∈ PWActive (e t) then 1 else 0) = _
    rw [fullDemand, Finset.sum_boole, Nat.cast_id]
    simpa using card (e t)
  · intro i
    simp [work, PWDay.give, PWDay.back]
  · intro j
    by_cases h : j ∈ PWActive (e t) <;>
      simp [work, PWDay.first, PWDay.own, PWDay.holder, previous, shift, h]
    split <;> omega

private lemma previousExact (f : ℕ → ℕ) (unit : ∀ t, f t ≤ 1)
    (often : ∀ s, 1 ≤ ∑ t ∈ Finset.Ico s (s + 4), f t) :
    PWExact 4 f (previous f) := by
  have count (t : ℕ) : PWSum (previous f) t = PWSum f t - 1 := by
    induction t with
    | zero => simp [PWSum]
    | succ t ih =>
      rw [sumStep, sumStep, ih, previous]
      have := unit t
      split <;> omega
  constructor
  · intro t
    rw [count, sumStep]
    have := unit t
    omega
  · intro b
    rw [count]
    have splitSum : PWSum f b + (∑ t ∈ Finset.Ico b (b + 4), f t) = PWSum f (b + 4) :=
      Finset.sum_range_add_sum_Ico f (Nat.le_add_right _ _)
    have := often b
    omega

private lemma workQueues (e : ℕ → PWReader k) (r : PWStream k)
    (hr : PWRefusals none r)
    (often : ∀ i s, 1 ≤ ∑ t ∈ Finset.Ico s (s + 4), shift e i t) :
    PWQueues (PWExact 4) r (work e) := by
  intro i
  have zero : PWReturned r i = fun _ => 0 := by
    funext t
    simp [PWReturned, hr t]
  rw [zero]
  constructor
  · simp [work, PWDay.back, PWExact, PWSum]
  · simp only [work, PWDay.first, PWDay.give, PWDay.own, Nat.sub_zero, Nat.add_zero]
    exact previousExact (shift e i) (fun t => by unfold shift; split <;> decide) (often i)

/-- Aggregate the exact queue inequalities and daily budgets. On the
full-pool rotation, the lower frequency bound forces a shift in every
four dates. Each reader's cumulative checks are their shift count less
one, with zero checks before the first shift. -/
theorem S_second_question_v1 (day : T_day_sum) (freq : T_shift_freq) :
    T_second_question := by
  unfold T_second_question
  intro k hk
  dsimp only
  constructor
  · intro D _ a r d _ hr path T
    obtain ⟨_, _, fits, queues⟩ := path
    have daily (t : ℕ) : (∑ i, (d t).first i) = k + 1 :=
      (fits t).1.trans (fullDemand _ _)
    obtain ⟨total, upper, lower⟩ := prefixBounds _ _ (k + 1) daily (allChecks r _ hr queues) T
    have cap := slots day hk d fits T
    refine ⟨total, upper, cap, ?_, lower⟩
    omega
  · obtain ⟨card, _, rotation, allow, test⟩ := freq.1 k hk
    obtain ⟨p, causal, ok⟩ := rotation 3 le_rfl _ allow test
    have often (a : PWStream k) (ha : PWLegal 3 Finset.univ a) (i : PWReader k) (s : ℕ) :
        1 ≤ ∑ t ∈ Finset.Ico s (s + 4), shift (p a) i t := by
      have h := ((ok a ha).2.2 i s 4).2
      by_contra hn
      have hz : (∑ t ∈ Finset.Ico s (s + 4), shift (p a) i t) = 0 := by omega
      unfold shift at hz
      rw [hz, Nat.mul_zero] at h
      omega
    refine ⟨fun a _ => work (p a), ⟨workCausal p causal, ?_⟩, ?_⟩
    · intro a r ha hr _
      exact ⟨(ok a ha).1, (ok a ha).2.1, workFits (p a) card, workQueues _ r hr (often a ha)⟩
    · intro a r ha _
      exact ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, often a ha⟩

end ProtectiveWithdrawal.Cards
