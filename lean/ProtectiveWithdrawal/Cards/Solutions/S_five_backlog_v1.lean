module

public import ProtectiveWithdrawal.Cards.Theorems.T_five_backlog
public import ProtectiveWithdrawal.Cards.Theorems.T_shift_freq
public import ProtectiveWithdrawal.Cards.Theorems.T_low_dates
public import ProtectiveWithdrawal.Cards.Theorems.T_block_policy
public import ProtectiveWithdrawal.Cards.Theorems.T_block_queue
public import ProtectiveWithdrawal.Cards.Theorems.T_queue_sizes
public import ProtectiveWithdrawal.Cards.Theorems.T_spacing
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- The personal queue just before day t, with service before arrivals. -/
private def pending (A S : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => pending A S t - S t + A t

private def used (A S : ℕ → ℕ) (t : ℕ) : ℕ :=
  min (pending A S t) (S t)

private lemma step (f : ℕ → ℕ) (t : ℕ) : PWSum f (t + 1) = PWSum f t + f t :=
  Finset.sum_range_succ f t

private lemma balance (A S : ℕ → ℕ) (t : ℕ) :
    PWSum (used A S) t + pending A S t = PWSum A t := by
  induction t with
  | zero => simp [PWSum, pending]
  | succ t ih =>
    rw [step, step A, pending, used]
    omega

/-- A cut at the last date on which the service could empty the queue
turns interval coverage into a bound on actual completion dates. -/
private lemma ordinaryExact {A S : ℕ → ℕ} {D : ℕ} (hd : 1 ≤ D) (cov : PWCover D A S) :
    PWExact D A (used A S) := by
  have cut (t : ℕ) : ∃ a ≤ t,
      PWSum (used A S) (t + 1) + PWSum S (a + 1) = PWSum A a + PWSum S (t + 1) := by
    induction t with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      rw [step (used A S) 0]
      simp [PWSum, used, pending]
    | succ t ih =>
      rw [step (used A S) (t + 1), used]
      by_cases h : pending A S (t + 1) ≤ S (t + 1)
      · refine ⟨t + 1, le_rfl, ?_⟩
        rw [min_eq_left h, balance]
      · obtain ⟨a, ha, he⟩ := ih
        refine ⟨a, Nat.le_succ_of_le ha, ?_⟩
        rw [min_eq_right (le_of_not_ge h), step S (t + 1)]
        omega
  constructor
  · intro t
    rw [step, used]
    exact (Nat.add_le_add_left (min_le_left _ _) _).trans (balance A S t).le
  · intro b
    obtain ⟨a, ha, he⟩ := cut (b + D - 1)
    rw [show b + D - 1 + 1 = b + D by omega] at he
    have hs : PWSum S (a + 1) + (∑ t ∈ Finset.Ico (a + 1) (b + D), S t) =
        PWSum S (b + D) := Finset.sum_range_add_sum_Ico S (by omega)
    rcases le_total a b with hab | hba
    · have hi : PWSum A a + (∑ t ∈ Finset.Ico a b, A t) = PWSum A b :=
        Finset.sum_range_add_sum_Ico A hab
      have bound := cov a b hab
      omega
    · have hi : PWSum A b ≤ PWSum A a := Finset.sum_le_sum_of_subset (Finset.range_mono hba)
      omega

-- The return boundary argument of S_exact_blocks_v1 applies independently
-- of how the ordinary checks are completed.
private lemma prefix_mono (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    PWSum f a ≤ PWSum f b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma prefix_step (f : ℕ → ℕ) (T j : ℕ) :
    PWSum f ((j + 1) * T) =
      PWSum f (j * T) + ∑ u ∈ Finset.range T, f (j * T + u) := by
  rw [Nat.succ_mul, PWSum, Finset.sum_range_add]
  rfl

/-- With no initial service, the totals at successive boundaries agree. -/
private lemma shifted_totals {T : ℕ} {R H : ℕ → ℕ}
    (start : ∀ u < T, H u = 0)
    (matchNext : ∀ j, (∑ u ∈ Finset.range T, H ((j + 1) * T + u)) =
      ∑ u ∈ Finset.range T, R (j * T + u)) (j : ℕ) :
    PWSum H ((j + 1) * T) = PWSum R (j * T) := by
  induction j with
  | zero =>
    simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, PWSum, Finset.range_zero,
      Finset.sum_empty]
    exact Finset.sum_eq_zero fun u hu => start u (Finset.mem_range.mp hu)
  | succ j ih =>
    rw [prefix_step H T (j + 1), prefix_step R T j, matchNext, ih]

private lemma returns_exact {T : ℕ} (ht : 1 ≤ T) {R H : ℕ → ℕ}
    (start : ∀ u < T, H u = 0)
    (matchNext : ∀ j, (∑ u ∈ Finset.range T, H ((j + 1) * T + u)) =
      ∑ u ∈ Finset.range T, R (j * T + u)) :
    PWExact (2 * T - 1) R H := by
  have cut (t : ℕ) : ∃ j, j * T ≤ t ∧ t < (j + 1) * T := by
    refine ⟨t / T, Nat.div_mul_le_self t T, ?_⟩
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ t ht
  constructor
  · intro t
    obtain ⟨j, hj, he⟩ := cut t
    calc
      PWSum H (t + 1) ≤ PWSum H ((j + 1) * T) := prefix_mono H he
      _ = PWSum R (j * T) := shifted_totals start matchNext j
      _ ≤ PWSum R t := prefix_mono R hj
  · rintro (_ | t)
    · exact Nat.zero_le _
    obtain ⟨j, hj, he⟩ := cut t
    calc
      PWSum R (t + 1) ≤ PWSum R ((j + 1) * T) := prefix_mono R he
      _ = PWSum H ((j + 1 + 1) * T) := (shifted_totals start matchNext (j + 1)).symm
      _ ≤ PWSum H (t + 1 + (2 * T - 1)) := by
        apply prefix_mono
        rw [Nat.succ_mul, Nat.succ_mul]
        omega

variable {k : ℕ}

private def intake (r : PWStream k) (d : ℕ → PWDay k) (i : PWReader k) (t : ℕ) :=
  (d t).first i - PWReturned r i t

private def actual (T : ℕ) (r : PWStream k) (d : ℕ → PWDay k) (t : ℕ) : PWDay k :=
  ((d t).holder, (d t).first,
    (fun i => used (intake r d i) (fun s => (d s).own i) t),
    (fun _ => 0), (fun i => if t < T then 0 else (d t).back i))

private lemma causalActual {p : PWTaskPolicy k} (pc : PWTaskCausal p) (T : ℕ) :
    PWTaskCausal (fun a r => actual T r (p a r)) := by
  intro a b r s t ha hr
  have same (u : ℕ) (hu : u ≤ t) : p a r u = p b s u :=
    pc a b r s u (fun v hv => ha v (hv.trans hu)) (fun v hv => hr v (hv.trans_le hu))
  have sizes (i : PWReader k) (u : ℕ) (hu : u ≤ t) :
      pending (intake r (p a r) i) (fun v => (p a r v).own i) u =
      pending (intake s (p b s) i) (fun v => (p b s v).own i) u := by
    induction u with
    | zero => rfl
    | succ u ih =>
      have lt : u < t := hu
      rw [pending, pending, ih lt.le]
      simp only [intake, PWReturned, same u lt.le, hr u lt]
  have now (i : PWReader k) := sizes i t le_rfl
  simp only [actual, used, same t le_rfl, now]

private lemma actualDay {T t n : ℕ} {r : PWStream k} {d : ℕ → PWDay k}
    (ok : PWDayOK 2 n (d t)) (hg : ∀ i, (d t).give i = 0) :
    PWDayOK 2 n (actual T r d t) := by
  obtain ⟨count, h, diag, rows, slots⟩ := ok
  have smaller (j) : (actual T r d t).own j ≤ (d t).own j :=
    min_le_right (pending (intake r d j) (fun v => (d v).own j) t) _
  refine ⟨count, ?_⟩
  by_cases early : t < T
  · refine ⟨fun _ _ => 0, fun _ => rfl, ?_, ?_⟩
    · intro i
      change (∑ _j : PWReader k, (0 : ℕ)) = 0 + (if t < T then 0 else (d t).back i)
      simp [early]
    · intro j
      rw [Finset.sum_const_zero, Nat.mul_zero, Nat.add_zero]
      exact (Nat.add_le_add_left (smaller j) ((d t).first j)).trans
        ((Nat.le_add_right _ _).trans (slots j))
  · refine ⟨h, diag, ?_, ?_⟩
    · intro i
      change (∑ j, h i j) = 0 + (if t < T then 0 else (d t).back i)
      rw [rows, hg, ite_eq_right early]
    · intro j
      exact (Nat.add_le_add_right (Nat.add_le_add_left (smaller j) ((d t).first j)) _).trans
        (slots j)

/-- Convert a reservation plan to one policy. The policy does not inspect
the auxiliary double labels or any future offers. -/
private lemma assemble {T D C g L : ℕ} {A : PWReader k → Finset (PWReader k)}
    {B rate : ℝ} {w : PWPolicy k} {p : PWTaskPolicy k}
    (ht : 1 ≤ T) (hd : 2 * T - 1 ≤ D) (pc : PWTaskCausal p)
    (roster : ∀ a, PWLegal g Finset.univ a →
      (∀ t i, a t = some i → w a t ∈ A i) ∧ ∃ X, PWBoundedLoads (w a) X B)
    (plan : ∀ a r, PWLegal g Finset.univ a → PWLegal L Finset.univ r → PWOffered r (p a r) →
      (∀ t, (p a r t).holder = w a t ∧ PWDayOK 2 (PWDemand rate t) (p a r t) ∧
        ∀ i, (p a r t).give i = 0) ∧
      ∀ i, let S := fun t => (p a r t).own i
           (∀ j, (∑ u ∈ Finset.range T, (p a r ((j + 1) * T + u)).back i) =
             ∑ u ∈ Finset.range T, PWReturned r i (j * T + u)) ∧
           PWCover D (intake r (p a r) i) S ∧
           ∀ b, pending (intake r (p a r) i) S b ≤ C) :
    ∃ q : PWTaskPolicy k, PWSchedule 2 g (some L) A B rate (PWExact D) q ∧
      ∀ a r, PWLegal g Finset.univ a → PWLegal L Finset.univ r → PWOffered r (q a r) →
        (∀ t, (q a r t).holder = w a t) ∧
        ∀ i, PWExact (2 * T - 1) (PWReturned r i) (fun t => (q a r t).back i) ∧
          (∀ t, (q a r t).give i = 0) ∧
          ∀ b, PWSum (fun t => (q a r t).first i - PWReturned r i t) b -
            PWSum (fun t => (q a r t).own i + (q a r t).give i) b ≤ C := by
  let q : PWTaskPolicy k := fun a r => actual T r (p a r)
  have ret (a r : PWStream k) (ha : PWLegal g Finset.univ a) (hr : PWLegal L Finset.univ r)
      (ho : PWOffered r (q a r)) (i : PWReader k) :
      PWExact (2 * T - 1) (PWReturned r i) (fun t => (q a r t).back i) := by
    apply returns_exact ht
    · intro u hu
      exact ite_eq_left hu
    · intro j
      refine Eq.trans ?_ (((plan a r ha hr ho).2 i).1 j)
      apply Finset.sum_congr rfl
      intro u _
      exact ite_eq_right (show ¬ (j + 1) * T + u < T by rw [Nat.succ_mul]; omega)
  refine ⟨q, ⟨causalActual pc T, ?_⟩, ?_⟩
  · intro a r ha hr ho
    obtain ⟨day, estimates⟩ := plan a r ha hr ho
    have same : (fun t => (q a r t).holder) = w a := funext fun t => (day t).1
    refine ⟨?_, ?_, fun t => actualDay (T := T) (r := r) (d := p a r)
      (day t).2.1 (day t).2.2, ?_⟩
    · intro t i h
      change (p a r t).holder ∈ A i
      rw [(day t).1]
      exact (roster a ha).1 t i h
    · rw [same]
      exact (roster a ha).2
    · intro i
      have h := ret a r ha hr ho i
      exact ⟨⟨h.1, fun b => (h.2 b).trans (prefix_mono _ (Nat.add_le_add_left hd b))⟩,
        ordinaryExact (by omega : 1 ≤ D) (estimates i).2.1⟩
  · intro a r ha hr ho
    obtain ⟨day, estimates⟩ := plan a r ha hr ho
    refine ⟨fun t => (day t).1, fun i => ⟨ret a r ha hr ho i, fun _ => rfl, ?_⟩⟩
    intro b
    let F := intake r (p a r) i
    let S := fun t => (p a r t).own i
    change PWSum F b - PWSum (used F S) b ≤ C
    rw [← balance F S b, Nat.add_sub_cancel_left]
    exact (estimates i).2.2 b

/-- Apply the size and coverage estimates to identical capacity data.
Here S counts reservations before the greedy service step. -/
private lemma estimates (queue : T_block_queue) (sizes : T_queue_sizes)
    (T m n : ℕ) (ht : 0 < T) (hn : 1 ≤ n)
    (r : PWStream k) (d : ℕ → PWDay k) (offered : PWOffered r d)
    (i : PWReader k) (Z : ℕ → ℕ) :
    let S := fun t => (d t).own i
    let R := PWReturned r i
    let H := fun t => (d t).back i
    let F := intake r d i
    let G := fun (f : ℕ → ℕ) j => ∑ u ∈ Finset.range T, f (j * T + u)
    (∀ t, (d t).first i ≤ S t + 2 * Z t) →
    (∀ t, S t ≤ 1) → G Z 0 = 0 →
    (∀ j, G H (j + 1) = G R j ∧ G Z (j + 1) ≤ m) →
    (∀ a b, a ≤ b → 2 * (∑ j ∈ Finset.Ico a b, G Z (j + 1)) ≤
      (∑ j ∈ Finset.Ico a b, G R j) + (n - 1)) →
    ((∀ j, 1 ≤ G S j) → PWCover ((4 * m + n + 1) * T) F S ∧
      ∀ b, pending F S b ≤ 4 * m + n) ∧
    (T = 10 → m = 1 → n = 5 →
      (∀ j u, u < T → 0 < Z (j * T + u) → ∀ v < u, R (j * T + v) = 0) →
      (∀ a, 7 ≤ ∑ t ∈ Finset.Ico a (a + 24), S t) →
      PWCover 24 F S ∧ ∀ b, pending F S b ≤ 7) := by
  intro S R H F G first one initial matched alternate
  have cost (t) : F t + R t ≤ S t + 2 * Z t := by
    have ret : PWReturned r i t ≤ (d t).first i := by
      unfold PWReturned
      split
      · exact offered t i ‹_›
      · exact Nat.zero_le _
    change (d t).first i - PWReturned r i t + PWReturned r i t ≤ _
    rw [Nat.sub_add_cancel ret]
    exact first t
  have limit (j) : G Z j ≤ m := by
    cases j with
    | zero => exact initial.le.trans (Nat.zero_le m)
    | succ j => exact (matched j).2
  have tests := queue T m n ht hn F S R H Z cost one initial matched alternate
  have bounds := (sizes F S (pending F S) rfl (fun t => by rw [pending]) one).2
    T m n ht hn R Z cost limit alternate
  exact ⟨fun marked => ⟨(tests.1 marked).2, bounds.1⟩,
    fun hT hm hn' early slots =>
      ⟨(tests.2 hT hm hn' early slots).2, bounds.2 hT hm hn' early⟩⟩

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

private def enoughShifts (e : ℕ → PWReader 2) : Prop :=
  ∀ (i : PWReader 2) (s t : ℕ), 3 * t ≤ 5 *
    (∑ d ∈ Finset.Ico s (s + t), if i ∈ PWActive (e d) then 1 else 0) + 9

private lemma firstFour {e : ℕ → PWReader 2} (h : enoughShifts e)
    (i : PWReader 2) (s : ℕ) : ∃ u < 4, i ∈ PWActive (e (s + u)) := by
  have count := h i s 4
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at count
  by_contra missing
  have zero : (∑ u ∈ Finset.range 4, if i ∈ PWActive (e (s + u)) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    exact ite_eq_right (fun hi => missing ⟨u, Finset.mem_range.mp hu, hi⟩)
  rw [zero] at count
  omega

/-- Two distinct dates with doubles would contribute two to the block sum. -/
private lemma distinctBlocks {z : ℕ → Option (PWReader 2)}
    (unique : ∀ j : ℕ, (∑ u ∈ Finset.range 10,
        if z (j * 10 + u) ≠ none then 1 else 0) ≤ 1)
    (s t : ℕ) (hst : s < t) (hs : z s ≠ none) (ht : z t ≠ none) :
    s / 10 * 10 + 10 ≤ t / 10 * 10 := by
  by_contra close
  have he : s / 10 * 10 + s % 10 = s := by omega
  have he' : s / 10 * 10 + t % 10 = t := by omega
  have ne : s % 10 ≠ t % 10 := by omega
  have sub : ({s % 10, t % 10} : Finset ℕ) ⊆ Finset.range 10 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    apply Finset.mem_range.mpr
    omega
  have bound : (∑ u ∈ ({s % 10, t % 10} : Finset ℕ),
      if z (s / 10 * 10 + u) ≠ none then 1 else 0) ≤ 1 :=
    (Finset.sum_le_sum_of_subset sub).trans (unique (s / 10))
  rw [Finset.sum_pair ne, he, he', ite_eq_left hs, ite_eq_left ht] at bound
  omega

/-- Low dates and doubles each cost at most three of the thirteen shifts.
They may overlap on a block's first date. -/
private lemma personalSlots (spacing : T_spacing) {e : ℕ → PWReader 2}
    (h : enoughShifts e) {z : ℕ → Option (PWReader 2)}
    (early : ∀ j u : ℕ, u < 10 → ∀ i, z (j * 10 + u) = some i →
      ∀ s < u, i ∉ PWActive (e (j * 10 + s)))
    (unique : ∀ j : ℕ, (∑ u ∈ Finset.range 10,
        if z (j * 10 + u) ≠ none then 1 else 0) ≤ 1)
    (i : PWReader 2) (S : ℕ → ℕ)
    (ordinary : ∀ t, t % 10 ≠ 0 → z t = none → i ∈ PWActive (e t) → S t = 1)
    (a : ℕ) : 7 ≤ ∑ t ∈ Finset.Ico a (a + 24), S t := by
  have delay (s : ℕ) (hs : z s ≠ none) : s / 10 * 10 ≤ s ∧ s ≤ s / 10 * 10 + 3 := by
    obtain ⟨j, hj⟩ : ∃ j, z s = some j := by
      cases eq : z s with
      | none => exact (hs eq).elim
      | some j => exact ⟨j, rfl⟩
    have eq : s / 10 * 10 + s % 10 = s := by omega
    have first := early (s / 10) (s % 10) (by omega) j (by rw [eq]; exact hj)
    obtain ⟨u, hu, work⟩ := firstFour h j (s / 10 * 10)
    have : ¬ u < s % 10 := fun lt => first u lt work
    omega
  have doubles := spacing.1 (fun s => z s ≠ none) (fun s => s / 10 * 10) 10 3
    delay (distinctBlocks unique) a 24 3 (by decide)
  have lows := spacing.1 (fun s => s % 10 = 0) (fun s => s) 10 0
    (fun _ _ => ⟨le_rfl, le_rfl⟩) (by intro s t lt hs ht; omega) a 24 3 (by decide)
  have compare : (∑ t ∈ Finset.Ico a (a + 24), if i ∈ PWActive (e t) then 1 else 0) ≤
      (∑ t ∈ Finset.Ico a (a + 24), S t) +
      (∑ t ∈ Finset.Ico a (a + 24), if t % 10 = 0 then 1 else 0) +
      (∑ t ∈ Finset.Ico a (a + 24), if z t ≠ none then 1 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    by_cases active : i ∈ PWActive (e t)
    · rw [ite_eq_left active]
      by_cases low : t % 10 = 0
      · rw [ite_eq_left low]; omega
      by_cases double : z t ≠ none
      · rw [ite_eq_left double]; omega
      rw [ordinary t low (not_ne_iff.mp double) active]
      omega
    · rw [ite_eq_right active]
      exact Nat.zero_le _
  have shifts := h i a 24
  omega

/-- In both constructions, choose a reservation plan, realize its
ordinary queue greedily, and idle all first-block return slots. -/
theorem S_five_backlog_v1 (freq : T_shift_freq) (calendar : T_low_dates)
    (staff : T_block_policy) (queue : T_block_queue) (sizes : T_queue_sizes)
    (spacing : T_spacing) : T_five_backlog := by
  unfold T_five_backlog
  constructor
  · intro k L B hk hL hcase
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
    let low := fun j => (calendar.1 k L m rate hk hL hm1 h0 hrate j).choose
    have cal := fun j => (calendar.1 k L m rate hk hL hm1 h0 hrate j).choose_spec
    have eligible (a : PWStream k) (ha : PWLegal g Finset.univ a) (j : ℕ) (i : PWReader k) :
        m + n ≤ ∑ u ∈ Finset.range T,
          if i ∈ PWActive (w a (j * T + u)) ∧ (2 ≤ k ∨ u ∉ low j) then 1 else 0 := by
      obtain ⟨X, hx⟩ := (legal a ha).2
      have work := ((freq.1 k hk).2.1 B (w a) X hx i (j * T) T).2
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at work
      apply enoughEligible (m := m) hL hcase (low j) (cal j).1 (cal j).2.1
        (fun u => w a (j * T + u)) i
      exact shiftSurplus (B := B) hL large work
    obtain ⟨p, pc, plan⟩ := staff k g L m rate true w low hk hL hm1 causal cal eligible
    refine assemble (T := T) (D := D) (C := 4 * m + n) ht (by omega) pc legal ?_
    intro a r ha hr offered
    obtain ⟨z, day, counts, marked, _⟩ := plan a r ha hr
    refine ⟨fun t => ⟨(day t).1, (day t).2.1, fun i => ((day t).2.2 i).1⟩, ?_⟩
    intro i
    obtain ⟨initial, matched, alternate⟩ := counts i
    refine ⟨fun j => (matched j).1, ?_⟩
    exact (estimates queue sizes T m n ht (by dsimp [n]; omega) r (p a r) offered i
      (fun t => if z t = some i then 1 else 0) (fun t => ((day t).2.2 i).2.2.1)
      (fun t => ((day t).2.2 i).2.1) initial matched alternate).1 (marked rfl i)
  · let A := PWAuth (Finset.univ : Finset (PWReader 2))
    obtain ⟨_, _, rotation, allowed, window⟩ := freq.1 2 (by decide)
    obtain ⟨w, causal, roster⟩ := rotation 3 le_rfl A allowed window
    have shifts (a : PWStream 2) (ha : PWLegal 3 Finset.univ a) : enoughShifts (w a) :=
      fun i s t => ((roster a ha).2.2 i s t).2
    let low := fun _ : ℕ => ({0} : Finset ℕ)
    have dates (j : ℕ) : low j ⊆ Finset.range 10 ∧ (low j).card = 1 ∧
        ∀ u < 10, PWDemand (29 / 10) (j * 10 + u) ≤ (if u ∈ low j then 2 else 2 + 1) := by
      refine ⟨by simp [low], by simp [low], ?_⟩
      intro u hu
      rw [calendar.2.1, show (j * 10 + u) % 10 = u by omega]
      by_cases h : u = 0 <;> simp [low, h]
    have eligible (a : PWStream 2) (ha : PWLegal 3 Finset.univ a) (j : ℕ) (i : PWReader 2) :
        1 ≤ ∑ u ∈ Finset.range 10,
          if i ∈ PWActive (w a (j * 10 + u)) ∧ (2 ≤ (2 : ℕ) ∨ u ∉ low j) then 1 else 0 := by
      obtain ⟨u, hu, active⟩ := firstFour (shifts a ha) i (j * 10)
      let f := fun u => if i ∈ PWActive (w a (j * 10 + u)) ∧ (2 ≤ (2 : ℕ) ∨ u ∉ low j)
                        then 1 else 0
      have one : f u = 1 := ite_eq_left ⟨active, Or.inl le_rfl⟩
      exact one.ge.trans (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (show u < 10 by omega)))
    obtain ⟨p, pc, plan⟩ := staff 2 3 5 1 (29 / 10) false w low (by decide)
      (by decide) le_rfl causal dates eligible
    have legal (a : PWStream 2) (ha : PWLegal 3 Finset.univ a) :
        (∀ t i, a t = some i → w a t ∈ A i) ∧ ∃ X, PWBoundedLoads (w a) X 9 := by
      obtain ⟨honor, loads, _⟩ := roster a ha
      refine ⟨honor, ?_⟩
      change ∃ X, PWBoundedLoads (w a) X ((9 : ℕ) : ℝ) at loads
      rwa [Nat.cast_ofNat] at loads
    obtain ⟨q, hq, more⟩ := assemble (T := 10) (D := 24) (C := 7) (L := 5)
        (rate := 29 / 10) (by decide) (by decide) pc legal (by
      intro a r ha hr offered
      obtain ⟨z, day, counts, _, sharp⟩ := plan a r ha hr
      obtain ⟨early, unique⟩ := sharp rfl le_rfl rfl
      refine ⟨fun t => ⟨(day t).1, (day t).2.1, fun i => ((day t).2.2 i).1⟩, ?_⟩
      intro i
      let S := fun t => (p a r t).own i
      let Z := fun t => if z t = some i then 1 else 0
      have noReturn (j u : ℕ) (hu : u < 10) (hz : 0 < Z (j * 10 + u)) (v : ℕ) (hv : v < u) :
          PWReturned r i (j * 10 + v) = 0 := by
        have dbl : z (j * 10 + u) = some i := by
          by_contra hn
          simp [Z, hn] at hz
        apply ite_eq_right
        intro ret
        exact early j u hu i dbl v hv
          (((day (j * 10 + v)).2.2 i).2.2.2.1 (offered _ _ ret))
      have good (t) : t % 10 ≠ 0 → z t = none → i ∈ PWActive (w a t) → S t = 1 := by
        intro high
        exact ((day t).2.2 i).2.2.2.2.2 (fun h => high (Finset.mem_singleton.mp h))
      have slots := personalSlots spacing (shifts a ha) early unique i S good
      obtain ⟨initial, matching, alternate⟩ := counts i
      refine ⟨fun j => (matching j).1, ?_⟩
      exact (estimates queue sizes 10 1 5 (by decide) (by decide) r (p a r) offered i Z
        (fun t => ((day t).2.2 i).2.2.1) (fun t => ((day t).2.2 i).2.1) initial matching
        alternate).2 rfl rfl rfl noReturn slots)
    exact ⟨q, hq, fun a r ha hr ho => (more a r ha hr ho).2⟩

end ProtectiveWithdrawal.Cards
