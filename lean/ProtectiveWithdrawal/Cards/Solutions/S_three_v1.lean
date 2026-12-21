module

public import ProtectiveWithdrawal.Cards.Theorems.T_three
public import ProtectiveWithdrawal.Cards.Theorems.T_shift_freq
public import ProtectiveWithdrawal.Cards.Theorems.T_low_dates
public import ProtectiveWithdrawal.Cards.Theorems.T_three_personal
public import ProtectiveWithdrawal.Cards.Theorems.T_three_common
public import ProtectiveWithdrawal.Cards.Theorems.T_oldest
public import ProtectiveWithdrawal.Cards.Theorems.T_realize
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- Ignore out-of-range references even on input streams with no shift guarantee.
private def slot (t : ℕ) (o : Option ℕ) (f : ℕ → ℕ) : ℕ :=
  (o.map fun d => if d < t then f d else 0).getD 0

private lemma slot_congr {t : ℕ} {o : Option ℕ} {f g : ℕ → ℕ}
    (h : ∀ d < t, f d = g d) : slot t o f = slot t o g := by
  cases o with
  | none => rfl
  | some d =>
    by_cases hd : d < t
    · simp [slot, hd, h d hd]
    · simp [slot, hd]

private lemma covered (oldest : T_oldest) (enter : ℕ → Bool) (pick : ℕ → Option ℕ)
    (past : ∀ t d, pick t = some d → d < t)
    (timely : ∀ d, enter d = true → ∃ t, d < t ∧ t ≤ d + 21 ∧ pick t = some d)
    (f : ℕ → ℕ) :
    PWCover 21 (fun d => if enter d then f d else 0) (fun t => slot t (pick t) f) := by
  have he : (fun t => slot t (pick t) f) = (fun t => ((pick t).map f).getD 0) := by
    funext t
    cases ho : pick t with
    | none => rfl
    | some d => simp [slot, past t d ho]
  rw [he]
  exact oldest.2.2 21 enter pick timely f

-- At a zero-demand date the common entry has weight zero.
private def commonWeight (q : ℕ → ℕ) (F : ℕ → PWReader 1) (i : PWReader 1) (d : ℕ) : ℕ :=
  if i = F d then min 1 (q d) else 0

private def giveWeight (q : ℕ → ℕ) (F : ℕ → PWReader 1) (r : PWStream 1)
    (i : PWReader 1) (d : ℕ) : ℕ :=
  commonWeight q F i d - PWReturned r i d

private def plan (q : ℕ → ℕ) (e : PWReader 1) (F : ℕ → PWReader 1)
    (P C : Option ℕ) (r : PWStream 1) (t : ℕ) : PWDay 1 :=
  (e, fun i => if i = F t then q t else 0,
    fun i => slot t P (fun d => if i = F d then 1 else 0),
    fun i => slot t C (giveWeight q F r i),
    fun i => slot t C (PWReturned r i))

private lemma plan_congr {q : ℕ → ℕ} {e e' : PWReader 1} {F G : ℕ → PWReader 1}
    {P P' C C' : Option ℕ} {r s : PWStream 1} {t : ℕ}
    (he : e = e') (hF : ∀ d ≤ t, F d = G d) (hp : P = P') (hc : C = C')
    (hr : ∀ d < t, r d = s d) :
    plan q e F P C r t = plan q e' G P' C' s t := by
  subst e' P' C'
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext i
    simp only [plan, hF t le_rfl]
  · funext i
    apply slot_congr
    intro d hd
    simp only [hF d hd.le]
  · funext i
    apply slot_congr
    intro d hd
    simp only [giveWeight, commonWeight, PWReturned, hF d hd.le, hr d hd]
  · funext i
    apply slot_congr
    intro d hd
    simp only [PWReturned, hr d hd]

private lemma returned_le {q : ℕ → ℕ} {e F : ℕ → PWReader 1} {P C : ℕ → Option ℕ}
    {r : PWStream 1} (offered : PWOffered r (fun t => plan q (e t) F (P t) (C t) r t))
    (i : PWReader 1) (d : ℕ) : PWReturned r i d ≤ commonWeight q F i d := by
  unfold PWReturned commonWeight
  by_cases hr : r d = some i
  · have h : 0 < (if i = F d then q d else 0) := offered d i hr
    rw [ite_eq_left hr]
    by_cases hi : i = F d
    · rw [ite_eq_left hi] at h ⊢
      omega
    · rw [ite_eq_right hi] at h
      omega
  · rw [ite_eq_right hr]
    exact Nat.zero_le _

-- Route the whole common load to H. The personal worker F has at most
-- two slots occupied including first readings.
private lemma route (d : PWDay 1) (q : ℕ) (F H : PWReader 1)
    (hf : F ∈ PWActive d.holder) (hh : H ∈ PWActive d.holder) (hne : F ≠ H)
    (first : ∀ i, d.first i = if i = F then q else 0)
    (own : ∃ u, q + u ≤ 2 ∧ ∀ i, d.own i = if i = F then u else 0)
    (common : ∃ o m, o ≠ H ∧ m ≤ 1 ∧ ∀ i, d.give i + d.back i = if i = o then m else 0) :
    PWDayOK 2 q d := by
  obtain ⟨u, hu, hown⟩ := own
  obtain ⟨o, m, ho, hm, hrow⟩ := common
  refine ⟨?_, fun i j => if j = H then (if i = o then m else 0) else 0, ?_, ?_, ?_⟩
  · simp only [first, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro i
    by_cases hi : i = H
    · simp [hi, Ne.symm ho]
    · simp [hi]
  · intro i
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hrow]
  · intro j
    rw [first, hown]
    by_cases hj : j = H
    · subst j
      simp only [Ne.symm hne, hh, ite_false, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
      omega
    · by_cases hjf : j = F
      · subst j
        simpa [hne, hf] using hu
      · simp [hj, hjf]

private lemma day_ok {q : ℕ → ℕ} {e F H : ℕ → PWReader 1} {P C : ℕ → Option ℕ}
    {r : PWStream 1} (hq : ∀ t, q t ≤ 2)
    (roles : ∀ t, F t ∈ PWActive (e t) ∧ H t ∈ PWActive (e t) ∧ F t ≠ H t)
    (hp : ∀ t d, P t = some d → d < t ∧ q d = 2 ∧ q t < 2 ∧ F d = F t)
    (hc : ∀ t d, C t = some d → d < t ∧ F d ≠ H t)
    (hr : ∀ i d, PWReturned r i d ≤ commonWeight q F i d) (t : ℕ) :
    PWDayOK 2 (q t) (plan q (e t) F (P t) (C t) r t) := by
  obtain ⟨hf, hh, hne⟩ := roles t
  refine route _ _ (F t) (H t) hf hh hne (fun _ => rfl) ?_ ?_
  · cases hpt : P t with
    | none =>
      refine ⟨0, hq t, ?_⟩
      intro i
      simp [PWDay.own, plan, slot]
    | some d =>
      obtain ⟨hd, _, hl, he⟩ := hp t d hpt
      refine ⟨1, by omega, ?_⟩
      intro i
      simp [PWDay.own, plan, slot, hd, he]
  · cases hct : C t with
    | none =>
      refine ⟨F t, 0, hne, by decide, ?_⟩
      intro i
      simp [PWDay.give, PWDay.back, plan, slot]
    | some d =>
      obtain ⟨hd, he⟩ := hc t d hct
      refine ⟨F d, min 1 (q d), he, min_le_left _ _, ?_⟩
      intro i
      simpa [PWDay.give, PWDay.back, plan, slot, hd, giveWeight, commonWeight] using
        Nat.sub_add_cancel (hr i d)

private lemma queues {q : ℕ → ℕ} {e F : ℕ → PWReader 1} {P C : ℕ → Option ℕ}
    {r : PWStream 1} (oldest : T_oldest) (hq : ∀ t, q t ≤ 2)
    (pp : ∀ t d, P t = some d → d < t) (cp : ∀ t d, C t = some d → d < t)
    (pt : ∀ d, q d = 2 → ∃ t, d < t ∧ t ≤ d + 18 ∧ P t = some d)
    (ct : ∀ d, ∃ t, d < t ∧ t ≤ d + 21 ∧ C t = some d)
    (hr : ∀ i d, PWReturned r i d ≤ commonWeight q F i d) :
    PWQueues (PWCover 21) r (fun t => plan q (e t) F (P t) (C t) r t) := by
  intro i
  have hcommon (f : ℕ → ℕ) : PWCover 21 f (fun t => slot t (C t) f) := by
    simpa only [ite_true] using
      covered oldest (fun _ => true) C cp (fun d _ => ct d) f
  refine ⟨hcommon (PWReturned r i), ?_⟩
  let personal := fun d => if q d = 2 then (if i = F d then 1 else 0) else 0
  have hpersonal : PWCover 21 personal
      (fun t => slot t (P t) (fun d => if i = F d then 1 else 0)) := by
    have bound : ∀ d, decide (q d = 2) = true →
        ∃ t, d < t ∧ t ≤ d + 21 ∧ P t = some d := by
      intro d hd
      obtain ⟨t, hdt, htd, h⟩ := pt d (of_decide_eq_true hd)
      exact ⟨t, hdt, by omega, h⟩
    simpa only [personal, decide_eq_true_eq] using
      covered oldest (fun d => decide (q d = 2)) P pp bound
        (fun d => if i = F d then 1 else 0)
  have splitOrdinary (d : ℕ) :
      (if i = F d then q d else 0) - PWReturned r i d =
        personal d + giveWeight q F r i d := by
    have hb := hr i d
    have hu := hq d
    unfold commonWeight at hb
    unfold personal giveWeight commonWeight
    by_cases hi : i = F d
    · rw [ite_eq_left hi] at hb
      by_cases hd : q d = 2
      · simp only [ite_eq_left hi, ite_eq_left hd]
        omega
      · simp only [ite_eq_left hi, ite_eq_right hd]
        omega
    · simp [hi]
  intro a b hab
  simp only [PWDay.first, PWDay.own, PWDay.give, plan, splitOrdinary, Finset.sum_add_distrib]
  exact Nat.add_le_add (hpersonal a b hab) (hcommon (giveWeight q F r i) a b hab)

/-- Use the sharp rotation at capacity five. Split each day's checks between
the two dated queues, prove slot and interval bounds, and realize the plan. -/
theorem S_three_v1 (shift : T_shift_freq) (low : T_low_dates)
    (personal : T_three_personal) (common : T_three_common)
    (oldest : T_oldest) (realize : T_realize) : T_three := by
  intro g A B rate hg ha feasible h0 hrate
  obtain ⟨hw, hb⟩ := shift.2 g hg A B ha feasible
  obtain ⟨w, cw, sw⟩ := (shift.1 1 le_rfl).2.2.1 g hg A ha hw
  let q := PWDemand rate
  have hq := low.2.2 rate h0 hrate
  obtain ⟨p, causalP, workP⟩ := personal q hq
  obtain ⟨c, causalC, workC⟩ := common
  let F (a : PWStream 1) := fun t => (p (w a) t).1
  let H (a : PWStream 1) := fun t => (p (w a) t).2.1
  let P (a : PWStream 1) := fun t => (p (w a) t).2.2
  let C (a : PWStream 1) := c (F a) (H a)
  let policy : PWTaskPolicy 1 := fun a r t => plan q (w a t) (F a) (P a t) (C a t) r t
  suffices valid : PWSchedule 2 g (some 1) A B rate (PWCover 21) policy by
    obtain ⟨p', hexact, _⟩ := realize 1 2 g (some 1) A B rate 21 (by decide) policy valid
    exact ⟨p', hexact⟩
  constructor
  · intro a b r s t hab hrs
    have ew : ∀ d ≤ t, w a d = w b d :=
      fun d hd => cw a b d (fun n hn => hab n (hn.trans hd))
    have ep : ∀ d ≤ t, p (w a) d = p (w b) d :=
      fun d hd => causalP _ _ d (fun n hn => ew n (hn.trans hd))
    have ef : ∀ d ≤ t, F a d = F b d := fun d hd => congrArg Prod.fst (ep d hd)
    have eh : ∀ d ≤ t, H a d = H b d := fun d hd => congrArg (fun x => x.2.1) (ep d hd)
    have eP : P a t = P b t := congrArg (fun x => x.2.2) (ep t le_rfl)
    have eC : C a t = C b t := causalC _ _ _ _ t ef eh
    exact plan_congr (ew t le_rfl) ef eP eC hrs
  intro a r legal _ offered
  obtain ⟨honor, ⟨X, hx, step, cap⟩, freq⟩ := sw a legal
  obtain ⟨roles, hp, timely⟩ := workP (w a)
  obtain ⟨hc, ct⟩ := workC (F a) (H a) (w a) roles (fun i s u => (freq i s u).1)
  have pt := timely (by
    intro i s
    have h := (freq i s 18).2
    omega)
  have hr : ∀ i d, PWReturned r i d ≤ commonWeight q (F a) i d :=
    returned_le (e := w a) (P := P a) (C := C a) offered
  refine ⟨honor, ⟨X, hx, step, ?_⟩, ?_, ?_⟩
  · intro t i
    have h : ((5 : ℕ) : ℝ) ≤ B := by rwa [Nat.cast_ofNat]
    exact (cap t i).trans h
  · exact day_ok (q := q) (e := w a) (F := F a) (H := H a) (P := P a) (C := C a)
      (fun t => (hq t).1) roles hp hc hr
  · exact queues (q := q) (e := w a) (P := P a) (C := C a) oldest (fun t => (hq t).1)
      (fun t d h => (hp t d h).1) (fun t d h => (hc t d h).1) pt ct hr

end ProtectiveWithdrawal.Cards
