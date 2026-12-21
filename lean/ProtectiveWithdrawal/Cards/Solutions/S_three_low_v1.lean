module

public import ProtectiveWithdrawal.Cards.Theorems.T_three_low
public import ProtectiveWithdrawal.Cards.Theorems.T_shift_freq
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma demand_le_one {rate : ℝ} (hr : 0 ≤ rate) (hu : rate ≤ 1) (t : ℕ) :
    PWDemand rate t ≤ 1 := by
  have h : ((t + 1 : ℕ) : ℝ) * rate ≤ (t : ℝ) * rate + 1 := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add le_rfl hu
  have hm := Nat.floor_mono h
  rw [Nat.floor_add_one (mul_nonneg (Nat.cast_nonneg t) hr)] at hm
  unfold PWDemand
  omega

private def lag (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => f t

private lemma next_date (a s : ℕ → ℕ) (hz : s 0 = 0) (hs : ∀ t, s (t + 1) = a t) :
    PWExact 1 a s := by
  have sums (t : ℕ) : PWSum s (t + 1) = PWSum a t := by
    induction t with
    | zero => simp [PWSum, hz]
    | succ t ih =>
      unfold PWSum at ih ⊢
      rw [Finset.sum_range_succ, ih, hs, Finset.sum_range_succ a]
  exact ⟨fun t => (sums t).le, fun b => (sums b).ge⟩

-- For each holder and each excluded reader, pick a different worker.
-- The first exclusion is yesterday's reader, the second today's checker.
private def fresh (pick : PWReader 1 → PWReader 1 → PWReader 1)
    (e old : PWReader 1) : PWReader 1 :=
  pick e (pick e old)

-- A dummy label is harmless on date zero or after a day without arrivals.
private def prior (pick : PWReader 1 → PWReader 1 → PWReader 1)
    (e : ℕ → PWReader 1) : ℕ → PWReader 1
  | 0 => 0
  | t + 1 => fresh pick (e t) (prior pick e t)

private lemma prior_congr (pick : PWReader 1 → PWReader 1 → PWReader 1)
    (e f : ℕ → PWReader 1) (t : ℕ) (h : ∀ u < t, e u = f u) :
    prior pick e t = prior pick f t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [prior, prior, h t (Nat.lt_succ_self _), ih (fun u hu => h u (Nat.lt_succ_of_lt hu))]

private def day (e old F : PWReader 1) (q m : ℕ) (returned : PWReader 1 → ℕ) : PWDay 1 :=
  (e, fun i => if i = F then q else 0, fun _ => 0,
    fun i => (if i = old then m else 0) - returned i, returned)

-- The single possible nonzero entry of the handover matrix is off diagonal.
private lemma fits (e old F H : PWReader 1) (q m : ℕ) (returned : PWReader 1 → ℕ)
    (hf : F ∈ PWActive e) (hh : H ∈ PWActive e) (hne : F ≠ H) (ho : H ≠ old)
    (hq : q ≤ 1) (hm : m ≤ 1)
    (hr : ∀ i, returned i ≤ if i = old then m else 0) :
    PWDayOK 2 q (day e old F q m returned) := by
  refine ⟨?_, fun i j => if j = H then (if i = old then m else 0) else 0, ?_, ?_, ?_⟩
  · simp only [PWDay.first, day, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro i
    by_cases hi : i = H
    · simp [hi, ho]
    · simp [hi]
  · intro i
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, PWDay.give, PWDay.back, day,
      Nat.sub_add_cancel (hr i)]
  · intro j
    simp only [PWDay.first, PWDay.own, PWDay.holder, day]
    by_cases hj : j = H
    · subst j
      simp only [Ne.symm hne, hh, ite_false, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
      omega
    · by_cases hjf : j = F
      · subst j
        simp [hne, hf]
        omega
      · simp [hj, hjf]

/-- Fix a choice for each exclusion before any requests or refusals. The
previous first reader depends only on past holders. Split yesterday's
demand by yesterday's refusal and transfer both parts in full. -/
theorem S_three_low_v1 (freq : T_shift_freq) : T_three_low := by
  intro g A B rate _ _ hr hu w hw valid
  have ex (e i : PWReader 1) : ∃ j ∈ PWActive e, j ≠ i := by
    have hc := (freq.1 1 le_rfl).1 e
    exact Finset.exists_mem_ne (by omega) i
  let pick (e i : PWReader 1) := Classical.choose (ex e i)
  have spec (e i) : pick e i ∈ PWActive e ∧ pick e i ≠ i :=
    Classical.choose_spec (ex e i)
  let q := PWDemand rate
  let old (a : PWStream 1) := prior pick (w a)
  let p : PWTaskPolicy 1 := fun a r t =>
    day (w a t) (old a t) (fresh pick (w a t) (old a t)) (q t) (lag q t)
      (fun i => lag (PWReturned r i) t)
  have give (a r : PWStream 1) (t : ℕ) (i : PWReader 1) :
      (p a r (t + 1)).give i = (p a r t).first i - PWReturned r i t := by
    rfl
  refine ⟨p, ⟨?_, ?_⟩, fun a r t => ⟨rfl, fun i => ⟨rfl, give a r t i, rfl⟩⟩⟩
  · intro a b r s t ha hrs
    have hp : old a t = old b t :=
      prior_congr pick (w a) (w b) t fun u hu =>
        hw a b u (fun v hv => ha v (hv.trans hu.le))
    have hb : (fun i => lag (PWReturned r i) t) = (fun i => lag (PWReturned s i) t) := by
      funext i
      cases t with
      | zero => rfl
      | succ t => simp only [lag, PWReturned, hrs t (Nat.lt_succ_self _)]
    simp only [p, hw a b t ha, hp, hb]
  intro a r ha _ offered
  obtain ⟨requests, loads⟩ := valid a ha
  refine ⟨requests, loads, ?_, ?_⟩
  · intro t
    have ch := spec (w a t) (old a t)
    have fr := spec (w a t) (pick (w a t) (old a t))
    refine fits _ _ _ _ _ _ _ fr.1 ch.1 fr.2 ch.2 (demand_le_one hr hu t) ?_ ?_
    · cases t with
      | zero => exact Nat.zero_le _
      | succ u => exact demand_le_one hr hu u
    · intro i
      cases t with
      | zero => exact Nat.zero_le _
      | succ u =>
        have le : PWReturned r i u ≤ (p a r u).first i := by
          unfold PWReturned
          split
          · rename_i h
            exact offered u i h
          · exact Nat.zero_le _
        simpa only [lag, old, prior, p, day, PWDay.first] using le
  · intro i
    constructor
    · exact next_date _ _ rfl (fun _ => rfl)
    · refine next_date _ _ ?_ ?_
      · simp [p, day, lag, PWDay.own, PWDay.give]
      · intro t
        rw [give]
        exact Nat.zero_add _

end ProtectiveWithdrawal.Cards
