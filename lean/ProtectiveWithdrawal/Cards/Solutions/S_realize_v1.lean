module

public import ProtectiveWithdrawal.Cards.Theorems.T_realize
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma sum_step (f : ℕ → ℕ) (t : ℕ) :
    PWSum f (t + 1) = PWSum f t + f t :=
  Finset.sum_range_succ f t

private lemma sum_split (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    PWSum f a + (∑ t ∈ Finset.Ico a b, f t) = PWSum f b :=
  Finset.sum_range_add_sum_Ico f hab

/-- Number completed before each date, with jobs numbered by arrival. -/
private def doneCount (A S : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => min (doneCount A S t + S t) (PWSum A t)

private lemma done_step (A S : ℕ → ℕ) (t : ℕ) :
    doneCount A S (t + 1) = min (doneCount A S t + S t) (PWSum A t) := by
  rw [doneCount]

private def used (A S : ℕ → ℕ) (t : ℕ) :=
  doneCount A S (t + 1) - doneCount A S t

private lemma done_le (A S : ℕ → ℕ) (t : ℕ) :
    doneCount A S t ≤ PWSum A t := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ t =>
    rw [sum_step, doneCount]
    exact (min_le_right _ _).trans (Nat.le_add_right _ _)

private lemma used_le (A S : ℕ → ℕ) (t : ℕ) : used A S t ≤ S t := by
  rw [used, done_step A S t]
  omega

private lemma sum_used (A S : ℕ → ℕ) (n : ℕ) :
    PWSum (used A S) n = doneCount A S n := by
  induction n with
  | zero => simp [PWSum, doneCount]
  | succ t ih =>
    rw [sum_step, ih, used]
    have h : doneCount A S t ≤ doneCount A S (t + 1) := by
      rw [done_step A S t]
      exact le_min (Nat.le_add_right _ _) (done_le A S t)
    exact Nat.add_sub_of_le h

/-- Date a is a cut after which every reservation was used. -/
private lemma attained (A S : ℕ → ℕ) (t : ℕ) :
    ∃ a ≤ t, doneCount A S (t + 1) + PWSum S (a + 1) =
      PWSum A a + PWSum S (t + 1) := by
  induction t with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simp [doneCount, PWSum]
  | succ t ih =>
    rw [done_step A S (t + 1)]
    by_cases h : PWSum A (t + 1) ≤ doneCount A S (t + 1) + S (t + 1)
    · refine ⟨t + 1, le_rfl, ?_⟩
      rw [min_eq_right h]
    · obtain ⟨a, ha, he⟩ := ih
      refine ⟨a, Nat.le_succ_of_le ha, ?_⟩
      rw [min_eq_left (le_of_not_ge h), sum_step S (t + 1)]
      omega

private lemma queue_exact {A S : ℕ → ℕ} {D : ℕ} (hd : 1 ≤ D) (h : PWCover D A S) :
    PWExact D A (used A S) := by
  constructor
  · intro t
    rw [sum_used, doneCount]
    exact min_le_right _ _
  · intro b
    rw [sum_used]
    have pos : b + D - 1 + 1 = b + D := by omega
    obtain ⟨a, ha, he⟩ := attained A S (b + D - 1)
    rw [pos] at he
    have hs := sum_split S (show a + 1 ≤ b + D by omega)
    rcases le_total a b with hab | hba
    · have ha' := sum_split A hab
      have cov := h a b hab
      omega
    · have ha' := sum_split A hba
      omega

private lemma used_congr {A A' S S' : ℕ → ℕ} {t : ℕ}
    (ha : ∀ u < t, A u = A' u) (hs : ∀ u ≤ t, S u = S' u) :
    used A S t = used A' S' t := by
  have eq (n : ℕ) (hn : n ≤ t + 1) : doneCount A S n = doneCount A' S' n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have sum_eq : PWSum A n = PWSum A' n := by
        apply Finset.sum_congr rfl
        intro u hu
        have := Finset.mem_range.mp hu
        exact ha u (by omega)
      rw [done_step A S n, done_step A' S' n, ih (by omega),
        hs n (by omega), sum_eq]
  rw [used, used, eq (t + 1) le_rfl, eq t (Nat.le_succ t)]

/-- Keep a prescribed number of units in a finite row. -/
private lemma trim_row {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (m : ℕ) (hm : m ≤ ∑ j ∈ s, f j) :
    ∃ g : α → ℕ, (∀ j, g j ≤ f j) ∧ (∑ j ∈ s, g j) = m := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.sum_empty] at hm
    exact ⟨f, fun _ => le_rfl, by rw [Finset.sum_empty]; omega⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hm
    obtain ⟨g, hg, he⟩ := ih (m - f i) (by omega)
    let h := fun j => if j = i then min m (f i) else g j
    refine ⟨h, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        exact (ite_eq_left rfl : h i = min m (f i)).le.trans (min_le_right _ _)
      · exact (ite_eq_right hj : h j = g j).le.trans (hg j)
    · have hh : (∑ j ∈ s, h j) = ∑ j ∈ s, g j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))
      rw [Finset.sum_insert hi, hh, he, show h i = min m (f i) from ite_eq_left rfl]
      omega

variable {k : ℕ}

private lemma trim_day {c n : ℕ} {d e : PWDay k} (hd : PWDayOK c n d)
    (holder : e.holder = d.holder) (first : e.first = d.first)
    (smaller : ∀ i, e.own i ≤ d.own i ∧ e.give i ≤ d.give i ∧ e.back i ≤ d.back i) :
    PWDayOK c n e := by
  obtain ⟨count, h, diag, rows, slots⟩ := hd
  have cut (i : PWReader k) :
      ∃ g : PWReader k → ℕ, (∀ j, g j ≤ h i j) ∧ (∑ j, g j) = e.give i + e.back i := by
    apply trim_row
    rw [rows]
    exact Nat.add_le_add (smaller i).2.1 (smaller i).2.2
  let g := fun i => Classical.choose (cut i)
  have small (i j) : g i j ≤ h i j := (Classical.choose_spec (cut i)).1 j
  refine ⟨by rw [first]; exact count, g, ?_, fun i => (Classical.choose_spec (cut i)).2, ?_⟩
  · intro i
    exact Nat.eq_zero_of_le_zero ((small i i).trans (diag i).le)
  · intro j
    rw [first, holder]
    have col : (∑ i, g i j) ≤ ∑ i, h i j := Finset.sum_le_sum fun i _ => small i j
    exact (Nat.add_le_add (Nat.add_le_add_left (smaller j).1 _)
      (Nat.mul_le_mul_left c col)).trans (slots j)

private def ordinary (r : PWStream k) (d : ℕ → PWDay k) (i : PWReader k) :=
  used (fun t => (d t).first i - PWReturned r i t)
    (fun t => (d t).own i + (d t).give i)

private def returned (r : PWStream k) (d : ℕ → PWDay k) (i : PWReader k) :=
  used (PWReturned r i) (fun t => (d t).back i)

/-- Prioritize the original reader's slots within the ordinary queue. -/
private def realizeDay (r : PWStream k) (d : ℕ → PWDay k) (t : ℕ) : PWDay k :=
  ((d t).holder, (d t).first,
    (fun i => min (ordinary r d i t) ((d t).own i)),
    (fun i => ordinary r d i t - (d t).own i),
    (fun i => returned r d i t))

private lemma reduced (r : PWStream k) (d : ℕ → PWDay k) (t : ℕ) (i : PWReader k) :
    (realizeDay r d t).own i ≤ (d t).own i ∧
    (realizeDay r d t).give i ≤ (d t).give i ∧
    (realizeDay r d t).back i ≤ (d t).back i := by
  refine ⟨min_le_right (ordinary r d i t) _, ?_, used_le (PWReturned r i)
    (fun u => (d u).back i) t⟩
  change ordinary r d i t - (d t).own i ≤ (d t).give i
  have h : ordinary r d i t ≤ (d t).own i + (d t).give i :=
    used_le (fun u => (d u).first i - PWReturned r i u)
      (fun u => (d u).own i + (d u).give i) t
  omega

private lemma realized_queues {r : PWStream k} {d : ℕ → PWDay k} {D : ℕ}
    (hd : 1 ≤ D) (hq : PWQueues (PWCover D) r d) :
    PWQueues (PWExact D) r (realizeDay r d) := by
  intro i
  refine ⟨queue_exact hd (hq i).1, ?_⟩
  have combined :
      (fun t => (realizeDay r d t).own i + (realizeDay r d t).give i) = ordinary r d i := by
    funext t
    change min (ordinary r d i t) ((d t).own i) +
      (ordinary r d i t - (d t).own i) = ordinary r d i t
    omega
  rw [combined]
  exact queue_exact hd (hq i).2

private lemma day_congr {r s : PWStream k} {d e : ℕ → PWDay k} {t : ℕ}
    (hr : ∀ u < t, r u = s u) (hd : ∀ u ≤ t, d u = e u) :
    realizeDay r d t = realizeDay s e t := by
  have same (i : PWReader k) (u : ℕ) (hu : u < t) :
      PWReturned r i u = PWReturned s i u := by
    simp only [PWReturned, hr u hu]
  have ho : (fun i => ordinary r d i t) = (fun i => ordinary s e i t) := by
    funext i
    apply used_congr
    · intro u hu
      rw [hd u hu.le, same i u hu]
    · intro u hu
      rw [hd u hu]
  have hb : (fun i => returned r d i t) = (fun i => returned s e i t) := by
    funext i
    apply used_congr (same i)
    intro u hu
    rw [hd u hu]
  let pack := fun (x : PWDay k) (o b : PWReader k → ℕ) =>
    (x.holder, x.first, (fun i => min (o i) (x.own i)), (fun i => o i - x.own i), b)
  change pack (d t) (fun i => ordinary r d i t) (fun i => returned r d i t) =
    pack (e t) (fun i => ordinary s e i t) (fun i => returned s e i t)
  rw [hd t le_rfl, ho, hb]

/-- Take only checks already available. For each queue the last cut
at which it was emptied witnesses the deadline via interval coverage.
Shrink each handover row to the checks actually performed. -/
theorem S_realize_v1 : T_realize := by
  unfold T_realize
  intro k c g mode A B rate D hd p hp
  refine ⟨fun a r => realizeDay r (p a r), ⟨?_, ?_⟩,
    fun a r t => ⟨rfl, rfl, reduced r (p a r) t⟩⟩
  · intro a b r s t ha hr
    apply day_congr hr
    intro u hu
    exact hp.1 a b r s u (fun v hv => ha v (hv.trans hu))
      (fun v hv => hr v (lt_of_lt_of_le hv hu))
  · intro a r ha hr offered
    obtain ⟨honor, loads, days, queues⟩ := hp.2 a r ha hr offered
    refine ⟨honor, loads, ?_, realized_queues hd queues⟩
    intro t
    exact trim_day (days t) rfl rfl (reduced r (p a r) t)

end ProtectiveWithdrawal.Cards
