module

public import ProtectiveWithdrawal.Cards.Theorems.T_rate_need
public import ProtectiveWithdrawal.Cards.Theorems.T_day_sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k g L D : ℕ} {A : PWReader k → Finset (PWReader k)}
  {B rate : ℝ} {p : PWTaskPolicy k}

private lemma silent (k g : ℕ) :
    PWLegal g Finset.univ (fun _ => (none : Option (PWReader k))) :=
  ⟨fun _ _ _ => Finset.mem_univ _, fun _ _ _ hs => (hs rfl).elim⟩

private lemma roster (h : PWSchedule 2 g (some L) A B rate (PWExact D) p) :
    PWFeasible g Finset.univ A B := by
  let r : PWStream k := fun _ => none
  refine ⟨fun a t => (p a r t).holder, ?_, ?_⟩
  · intro a b t hab
    exact congrArg PWDay.holder (h.1 a b r r t hab (fun _ _ => rfl))
  · intro a ha
    have ok := h.2 a r ha (silent k L) (by simp [PWOffered, r])
    exact ⟨ok.1, ok.2.1⟩

private lemma partialAdd (f g : ℕ → ℕ) (b : ℕ) :
    PWSum (fun t => f t + g t) b = PWSum f b + PWSum g b :=
  Finset.sum_add_distrib

private lemma partialStep (f : ℕ → ℕ) (b : ℕ) :
    PWSum f (b + 1) = PWSum f b + f b := Finset.sum_range_succ _ _

private lemma partialMono (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    PWSum f a ≤ PWSum f b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ => Nat.zero_le _)

private lemma demandSum (hr : 0 ≤ rate) (b : ℕ) :
    PWSum (PWDemand rate) b = ⌊(b : ℝ) * rate⌋₊ := by
  induction b with
  | zero => simp [PWSum]
  | succ b ih =>
    have hm : ⌊(b : ℝ) * rate⌋₊ ≤ ⌊((b + 1 : ℕ) : ℝ) * rate⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ b) hr)
    rw [partialStep, ih, PWDemand, Nat.add_sub_of_le hm]

private lemma demandPositive (hr : 1 ≤ rate) (t : ℕ) :
    0 < PWDemand rate t := by
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (zero_le_one.trans hr)
  have he : (t : ℝ) * rate + 1 ≤ ((t + 1 : ℕ) : ℝ) * rate := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add le_rfl hr
  have hm := Nat.floor_mono he
  rw [Nat.floor_add_one h0] at hm
  unfold PWDemand
  omega

private def returns (r : PWStream k) (t : ℕ) : ℕ := ∑ i, PWReturned r i t

-- At the next planned refusal, all past refusals have cleared the spacing.
private def ready (L : ℕ) (p : PWTaskPolicy k) (r : PWStream k) (t : ℕ) : Prop :=
  PWLegal L Finset.univ r ∧ PWOffered r (p (fun _ => none) r) ∧
  ∀ u, r u ≠ none → u + L ≤ t

private lemma readySilent (L : ℕ) (p : PWTaskPolicy k) (t : ℕ) :
    ready L p (fun _ => none) t :=
  ⟨silent k L, by simp [PWOffered], by simp⟩

-- Read the first assignments on a play with no further refusals. Causality
-- keeps those assignments fixed when the selected reader returns a check.
private lemma refuse (h : PWSchedule 2 g (some L) A B rate (PWExact D) p)
    (hL : 1 ≤ L) (hr : 1 ≤ rate) (r : PWStream k) (t : ℕ) (old : ready L p r t) :
    ∃ s : PWStream k, ready L p s (t + L) ∧ returns s t = 1 ∧
      PWSum (returns s) t = PWSum (returns r) t := by
  let a : PWStream k := fun _ => none
  have path := h.2 a r (silent k g) old.1 old.2.1
  obtain ⟨i, hi⟩ : ∃ i, 0 < (p a r t).first i := by
    by_contra hno
    have hz : (∑ j, (p a r t).first j) = 0 := by
      exact Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (le_of_not_gt (fun hj => hno ⟨j, hj⟩))
    rw [(path.2.2.1 t).1] at hz
    exact (demandPositive hr t).ne' hz
  let s : PWStream k := fun u => if u = t then some i else r u
  have earlier (u : ℕ) (hu : u < t) : s u = r u := ite_eq_right hu.ne
  have whenS (u : ℕ) (hu : s u ≠ none) : u = t ∨ u + L ≤ t := by
    by_cases he : u = t
    · exact Or.inl he
    · exact Or.inr (old.2.2 u (by simpa [s, he] using hu))
  have legal : PWLegal L Finset.univ s := by
    refine ⟨fun _ _ _ => Finset.mem_univ _, ?_⟩
    intro u v huv hu hv
    have hu' := whenS u hu
    have hv' := whenS v hv
    by_cases he : v = t
    · omega
    · rw [earlier u (by omega)] at hu
      rw [earlier v (by omega)] at hv
      exact old.1.2 u v huv hu hv
  have offered : PWOffered s (p a s) := by
    intro u j hj
    have hu := whenS u (by rw [hj]; simp)
    rw [h.1 a a s r u (fun _ _ => rfl) (fun v hv => earlier v (by omega))]
    by_cases he : u = t
    · subst u
      have hij : i = j := Option.some.inj ((show s t = some i by simp [s]).symm.trans hj)
      rw [← hij]
      exact hi
    · rw [earlier u (by omega)] at hj
      exact old.2.1 u j hj
  refine ⟨s, ⟨legal, offered, fun u hu => ?_⟩, ?_, ?_⟩
  · have := whenS u hu
    omega
  · simp [returns, PWReturned, s]
  · apply Finset.sum_congr rfl
    intro u hu
    simp only [returns, PWReturned, earlier u (Finset.mem_range.mp hu)]

private lemma many (h : PWSchedule 2 g (some L) A B rate (PWExact D) p)
    (hL : 1 ≤ L) (hr : 1 ≤ rate) (n : ℕ) :
    ∃ r : PWStream k, ready L p r (n * L) ∧ n ≤ PWSum (returns r) (n * L) := by
  induction n with
  | zero => exact ⟨_, readySilent L p _, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨r, old, hn⟩ := ih
    obtain ⟨s, good, one, eq⟩ := refuse h hL hr r _ old
    rw [Nat.succ_mul]
    refine ⟨s, good, le_trans ?_ (partialMono _ (Nat.add_le_add (Nat.le_refl (n * L)) hL))⟩
    rw [partialStep, eq, one]
    exact Nat.succ_le_succ hn

private lemma combine {a b f g : ℕ → ℕ} (ha : PWExact D a f) (hb : PWExact D b g) :
    PWExact D (fun t => a t + b t) (fun t => f t + g t) := by
  constructor
  · intro t
    rw [partialAdd, partialAdd]
    exact Nat.add_le_add (ha.1 t) (hb.1 t)
  · intro t
    rw [partialAdd, partialAdd]
    exact Nat.add_le_add (ha.2 t) (hb.2 t)

private lemma transposeDays (a : PWReader k → ℕ → ℕ) (b : ℕ) :
    PWSum (fun t => ∑ i, a i t) b = ∑ i, PWSum (a i) b :=
  Finset.sum_comm

private lemma combineReaders (a f : PWReader k → ℕ → ℕ)
    (h : ∀ i, PWExact D (a i) (f i)) :
    PWExact D (fun t => ∑ i, a i t) (fun t => ∑ i, f i t) := by
  constructor
  · intro t
    rw [transposeDays, transposeDays]
    exact Finset.sum_le_sum fun i _ => (h i).1 t
  · intro t
    rw [transposeDays, transposeDays]
    exact Finset.sum_le_sum fun i _ => (h i).2 t

-- Charge an ordinary check once even when it is handed over, and every
-- returned check twice. The first convention gives a lower bound on usage.
private def charged (d : PWDay k) : ℕ :=
  ∑ i, (d.own i + d.give i + d.back i + d.back i)

private lemma chargedDay (slots : T_day_sum) (hk : 1 ≤ k) {d : PWDay k}
    {q : ℕ} (ok : PWDayOK 2 q d) :
    q + charged d ≤ 2 * (k + 1) := by
  have hs := slots k 2 q d hk ok
  rw [ok.1] at hs
  simp only [charged, Finset.sum_add_distrib]
  omega

private lemma chargedExact {a r : PWStream k} {d : ℕ → PWDay k}
    (path : PWPath 2 A B rate (PWExact D) a r d) (ho : PWOffered r d) :
    PWExact D (fun t => PWDemand rate t + returns r t) (fun t => charged (d t)) := by
  have he (i : PWReader k) :
      PWExact D (fun t => (d t).first i + PWReturned r i t)
        (fun t => (d t).own i + (d t).give i + (d t).back i + (d t).back i) := by
    obtain ⟨hb, hf⟩ := path.2.2.2 i
    have eq : (fun t => (d t).first i - PWReturned r i t + PWReturned r i t) =
        (fun t => (d t).first i) := by
      funext t
      apply Nat.sub_add_cancel
      unfold PWReturned
      split
      · exact ho t i ‹_›
      · exact Nat.zero_le _
    have h := combine hf hb
    rw [eq] at h
    exact combine h hb
  have daily : (fun t => PWDemand rate t + returns r t) =
      (fun t => ∑ i, ((d t).first i + PWReturned r i t)) := by
    funext t
    rw [Finset.sum_add_distrib, (path.2.2.1 t).1]
    rfl
  rw [daily]
  exact combineReaders (fun i t => (d t).first i + PWReturned r i t)
    (fun i t => (d t).own i + (d t).give i + (d t).back i + (d t).back i) he

private lemma workBound (slots : T_day_sum) (hk : 1 ≤ k)
    {a r : PWStream k} {d : ℕ → PWDay k}
    (path : PWPath 2 A B rate (PWExact D) a r d) (ho : PWOffered r d) (b : ℕ) :
    PWSum (PWDemand rate) (b + D) + PWSum (PWDemand rate) b + PWSum (returns r) b ≤
      (b + D) * (2 * (k + 1)) := by
  have c := (chargedExact path ho).2 b
  rw [partialAdd] at c
  have cap : PWSum (fun t => PWDemand rate t + charged (d t)) (b + D) ≤
      ∑ _t ∈ Finset.range (b + D), 2 * (k + 1) :=
    Finset.sum_le_sum fun t _ => chargedDay slots hk (path.2.2.1 t)
  rw [partialAdd, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_range] at cap
  omega

private lemma everyBlock (slots : T_day_sum) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hr : 1 ≤ rate) (h : PWSchedule 2 g (some L) A B rate (PWExact D) p)
    (n : ℕ) :
    2 * ⌊((n * L : ℕ) : ℝ) * rate⌋₊ + n ≤ (n * L + D) * (2 * (k + 1)) := by
  obtain ⟨r, good, count⟩ := many h hL hr n
  have path := h.2 (fun _ => none) r (silent k g) good.1 good.2.1
  have hw := workBound slots hk path good.2.1 (n * L)
  have hm := partialMono (PWDemand rate) (Nat.le_add_right (n * L) D)
  rw [← demandSum (zero_le_one.trans hr)]
  omega

-- An excess of delta per block would eventually exceed both the deadline
-- allowance and the total error from replacing floors by real values.
private lemma compareRate (k L D : ℕ) (hL : 1 ≤ L)
    (blocks : ∀ n : ℕ, 2 * ⌊((n * L : ℕ) : ℝ) * rate⌋₊ + n ≤
      (n * L + D) * (2 * (k + 1))) :
    rate ≤ (k : ℝ) + 1 - 1 / (2 * (L : ℝ)) := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have pos : 0 < 2 * (L : ℝ) := by linarith
  by_contra bad
  have gap : 1 / (2 * (L : ℝ)) > (k : ℝ) + 1 - rate := by linarith
  let delta := 1 - ((k : ℝ) + 1 - rate) * (2 * L)
  have large : 0 < delta := sub_pos.mpr ((lt_div_iff₀ pos).mp gap)
  obtain ⟨n, hn⟩ := exists_nat_gt (((D : ℝ) * (2 * (k + 1 : ℝ)) + 2) / delta)
  have hhigh := (div_lt_iff₀ large).mp hn
  unfold delta at hhigh
  have low := Nat.lt_floor_add_one (((n * L : ℕ) : ℝ) * rate)
  have upper := Nat.cast_le (α := ℝ) |>.mpr (blocks n)
  push_cast at low upper
  linarith only [low, upper, hhigh]

private lemma rateBound (slots : T_day_sum) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (h : PWSchedule 2 g (some L) A B rate (PWExact D) p) :
    rate ≤ (k : ℝ) + 1 - 1 / (2 * (L : ℝ)) := by
  by_cases hr : 1 ≤ rate
  · exact compareRate k L D hL (everyBlock slots hk hL hr h)
  · have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hw : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have small : 1 / (2 * (L : ℝ)) ≤ 1 :=
      (div_le_iff₀ (by linarith : 0 < 2 * (L : ℝ))).mpr (by linarith)
    linarith

-- The single date between consecutive prefixes gives the obstruction at D=1.
private lemma oneDay (slots : T_day_sum) (A : PWReader 2 → Finset (PWReader 2))
    (B : ℝ) (p : PWTaskPolicy 2) :
    ¬ PWSchedule 2 3 (some 5) A B (29 / 10) (PWExact 1) p := by
  intro h
  obtain ⟨r, good, one, _⟩ := refuse h (by decide) (by norm_num) _ 1 (readySilent 5 p 1)
  have path := h.2 (fun _ => none) r (silent 2 3) good.1 good.2.1
  have exactQ := chargedExact path good.2.1
  have early := exactQ.1 1
  have due := exactQ.2 (1 + 1)
  rw [partialStep _ 1, partialStep _ (1 + 1), one] at due
  have day := chargedDay slots (by decide : 1 ≤ 2) (path.2.2.1 2)
  have f1 : ⌊(1 : ℝ) * (29 / 10)⌋₊ = 2 :=
    (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have f2 : ⌊(2 : ℝ) * (29 / 10)⌋₊ = 5 :=
    (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have f3 : ⌊(3 : ℝ) * (29 / 10)⌋₊ = 8 :=
    (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have q1 : PWDemand (29 / 10) 1 = 3 := by
    unfold PWDemand
    rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, Nat.cast_one, f1, f2]
  have q2 : PWDemand (29 / 10) 2 = 3 := by
    unfold PWDemand
    rw [show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num, f2, f3]
  rw [q1] at due
  rw [show (1 : ℕ) + 1 = 2 by rfl] at due early
  rw [q2] at day
  omega

/-- Silence gives a roster policy. When each day has an arrival, select an
eligible return at the start of each of n blocks, then count the slots
used by the deadline. A single return suffices for the five-reader example. -/
theorem S_rate_need_v1 (slots : T_day_sum) : T_rate_need := by
  unfold T_rate_need
  refine ⟨?_, oneDay slots⟩
  intro k g A B L rate hk _ _ hL _ D _ p h
  exact ⟨roster h, rateBound slots hk hL h⟩

end ProtectiveWithdrawal.Cards
