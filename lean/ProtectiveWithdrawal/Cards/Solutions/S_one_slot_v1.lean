module

public import ProtectiveWithdrawal.Cards.Theorems.T_one_slot
public import ProtectiveWithdrawal.Cards.Theorems.T_shift_freq
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k : ℕ}

private def prior : Option (PWReader k) → Finset (PWReader k)
  | none => ∅
  | some e => PWActive e

private def Picks (S T : Finset (PWReader k)) (r : Option (PWReader k))
    (f : PWReader k → PWReader k) : Prop :=
  (∀ i ∈ S, f i ∈ T) ∧
  (∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) ∧
  (∀ i ∈ S, r = some i → f i ≠ i)

-- Choose a bijection and send the one specified source, if present,
-- to a distinct worker by composing with a transposition.
private lemma pick (hk : 1 ≤ k) (hc : ∀ e : PWReader k, (PWActive e).card = k + 1)
    (x : Option (PWReader k)) (e : PWReader k) (r : Option (PWReader k)) :
    ∃ f, Picks (prior x) (PWActive e) r f := by
  classical
  cases x with
  | none => exact ⟨id, by simp [Picks, prior]⟩
  | some b =>
    let S := PWActive b
    let T := PWActive e
    let u : S ≃ T := Fintype.equivOfCardEq (by simp [S, T, hc])
    have existsMap : ∃ v : S ≃ T, ∀ i : S, r = some i.val → (v i).val ≠ i.val := by
      by_cases h : ∃ i : S, r = some i.val
      · obtain ⟨i, hi⟩ := h
        have many : 1 < T.card := by rw [show T.card = k + 1 from hc e]; omega
        obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne many i.val
        refine ⟨u.trans (Equiv.swap (u i) ⟨j, hj⟩), ?_⟩
        intro a ha
        have eq : a = i := Subtype.ext (Option.some.inj (ha.symm.trans hi))
        subst a
        rw [Equiv.trans_apply, Equiv.swap_apply_left]
        exact hne
      · exact ⟨u, fun i hi => (h ⟨i, hi⟩).elim⟩
    obtain ⟨v, hv⟩ := existsMap
    let f (i : PWReader k) := if hi : i ∈ S then (v ⟨i, hi⟩).val else i
    change ∃ f, Picks S T r f
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i hi
      simpa only [f, dite_eq_left hi] using (v ⟨i, hi⟩).property
    · intro i hi j hj hij
      simp only [f, dite_eq_left hi, dite_eq_left hj] at hij
      exact congrArg Subtype.val (v.injective (Subtype.ext hij))
    · intro i hi hr
      simpa only [f, dite_eq_left hi] using hv ⟨i, hi⟩ hr

private def oneDay (S : Finset (PWReader k)) (e : PWReader k)
    (r : Option (PWReader k)) (f : PWReader k → PWReader k) : PWDay k :=
  (e, (fun i => if i ∈ PWActive e then 1 else 0),
    (fun i => if i ∈ S ∧ f i = i then 1 else 0),
    (fun i => if i ∈ S ∧ f i ≠ i ∧ r ≠ some i then 1 else 0),
    (fun i => if r = some i then 1 else 0))

private def hand (S : Finset (PWReader k)) (f : PWReader k → PWReader k)
    (i j : PWReader k) : ℕ :=
  if i ∈ S ∧ f i ≠ i then (if f i = j then 1 else 0) else 0

-- A worker taking a personal check cannot also receive a handover.
private lemma col (S T : Finset (PWReader k)) (r : Option (PWReader k))
    (f : PWReader k → PWReader k) (hf : Picks S T r f) (j : PWReader k) :
    (if j ∈ S ∧ f j = j then 1 else 0) + (∑ i, hand S f i j) ≤
      if j ∈ T then 1 else 0 := by
  by_cases hit : ∃ i ∈ S, f i = j
  · obtain ⟨i, hi, hij⟩ := hit
    have hj : j ∈ T := hij ▸ hf.1 i hi
    rw [ite_eq_left hj, Finset.sum_eq_single i]
    · by_cases h : j ∈ S ∧ f j = j
      · have eq := hf.2.1 i hi j h.1 (hij.trans h.2.symm)
        subst i
        simp [hand, h.1, h.2]
      · rw [ite_eq_right h]
        unfold hand
        split_ifs <;> decide
    · intro a _ hne
      by_cases ha : a ∈ S
      · have ne : f a ≠ j := fun he => hne (hf.2.1 a ha i hi (he.trans hij.symm))
        simp [hand, ne]
      · simp [hand, ha]
    · simp
  · have noOwn : ¬ (j ∈ S ∧ f j = j) := fun h => hit ⟨j, h⟩
    rw [ite_eq_right noOwn, Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro i _
      by_cases hi : i ∈ S
      · have ne : f i ≠ j := fun he => hit ⟨i, hi, he⟩
        simp [hand, ne]
      · simp [hand, hi]

private lemma fits (S : Finset (PWReader k)) (e : PWReader k)
    (r : Option (PWReader k)) (f : PWReader k → PWReader k)
    (hc : (PWActive e).card = k + 1) (hf : Picks S (PWActive e) r f)
    (hr : ∀ i, r = some i → i ∈ S) (t : ℕ) :
    PWDayOK 1 (PWDemand ↑(k + 1 : ℕ) t) (oneDay S e r f) := by
  refine ⟨?_, hand S f, ?_, ?_, ?_⟩
  · change (∑ i, if i ∈ PWActive e then 1 else 0) = _
    rw [PWDemand, ← Nat.cast_mul, ← Nat.cast_mul, Nat.floor_natCast, Nat.floor_natCast,
      Nat.succ_mul t (k + 1), Nat.add_sub_cancel_left, Finset.sum_boole, Nat.cast_id]
    simpa using hc
  · intro i
    by_cases h : f i = i <;> simp [hand, h]
  · intro i
    by_cases h : r = some i
    · have hi := hr i h
      have hn := hf.2.2 i hi h
      simp [hand, oneDay, PWDay.give, PWDay.back, hi, hn, h]
    · by_cases hi : i ∈ S <;> by_cases hn : f i = i <;>
        simp [hand, oneDay, PWDay.give, PWDay.back, hi, hn, h]
  · intro j
    have bound := col S (PWActive e) r f hf j
    simp only [PWDay.first, PWDay.own, PWDay.holder, oneDay, one_mul]
    by_cases hj : j ∈ PWActive e <;> simp only [hj, ite_true, ite_false] at bound ⊢ <;> omega

private lemma ordinary (S : Finset (PWReader k)) (e : PWReader k)
    (r : Option (PWReader k)) (f : PWReader k → PWReader k)
    (hf : Picks S (PWActive e) r f) (i : PWReader k) :
    (oneDay S e r f).own i + (oneDay S e r f).give i =
      (if i ∈ S then 1 else 0) - (if r = some i then 1 else 0) := by
  by_cases hi : i ∈ S
  · by_cases hr : r = some i
    · simp [PWDay.own, PWDay.give, oneDay, hi, hr, hf.2.2 i hi hr]
    · by_cases hn : f i = i <;> simp [PWDay.own, PWDay.give, oneDay, hi, hr, hn]
  · simp [PWDay.own, PWDay.give, oneDay, hi]

private lemma shifted (a s : ℕ → ℕ) (hz : s 0 = 0) (hs : ∀ t, s (t + 1) = a t) :
    PWExact 1 a s := by
  have sums (t : ℕ) : PWSum s (t + 1) = PWSum a t := by
    induction t with
    | zero => simp [PWSum, hz]
    | succ t ih =>
      unfold PWSum at ih ⊢
      rw [Finset.sum_range_succ, ih, hs, Finset.sum_range_succ a]
  exact ⟨fun t => (sums t).le, fun b => (sums b).ge⟩

/-- Choose the routes once for each pair of consecutive holders and
previous refusal. Both service sequences are the respective arrivals
delayed by exactly one date. -/
theorem S_one_slot_v1 (freq : T_shift_freq) : T_one_slot := by
  intro k g A B L hk _ _ _ w hw valid
  have hc := (freq.1 k hk).1
  let f (x : Option (PWReader k)) (e : PWReader k) (r : Option (PWReader k)) :=
    Classical.choose (pick hk hc x e r)
  have hf (x e r) : Picks (prior x) (PWActive e) r (f x e r) :=
    Classical.choose_spec (pick hk hc x e r)
  let day (x e r) := oneDay (prior x) e r (f x e r)
  let p (a r : PWStream k) : ℕ → PWDay k
    | 0 => day none (w a 0) none
    | t + 1 => day (some (w a t)) (w a (t + 1)) (r t)
  have same (a r t) : (p a r t).holder = w a t ∧
      ∀ i, (p a r t).first i = if i ∈ PWActive (w a t) then 1 else 0 := by
    cases t <;> exact ⟨rfl, fun _ => rfl⟩
  refine ⟨p, ⟨?_, ?_⟩, same⟩
  · intro a b r s t ha hr
    have now := hw a b t ha
    cases t with
    | zero => simp only [p, now]
    | succ t =>
      have prev := hw a b t (fun u hu => ha u (Nat.le_succ_of_le hu))
      simp only [p, now, prev, hr t (Nat.lt_succ_self _)]
  intro a r ha _ offered
  obtain ⟨requests, X, loads⟩ := valid a ha
  refine ⟨?_, ⟨X, ?_⟩, ?_, ?_⟩
  · intro t i h
    rw [(same a r t).1]
    exact requests t i h
  · have holders : (fun t => (p a r t).holder) = w a := funext fun t => (same a r t).1
    rw [holders]
    exact loads
  · intro t
    cases t with
    | zero =>
      exact fits _ _ _ _ (hc _) (hf none (w a 0) none) (by simp) 0
    | succ u =>
      apply fits _ _ _ _ (hc _) (hf (some (w a u)) (w a (u + 1)) (r u))
      intro i h
      have pos := offered u i h
      rw [(same a r u).2 i] at pos
      by_contra hn
      change i ∉ PWActive (w a u) at hn
      simp [hn] at pos
  · intro i
    constructor
    · exact shifted _ _ rfl (fun _ => rfl)
    · apply shifted
      · simp [p, day, prior, oneDay, PWDay.own, PWDay.give]
      · intro u
        rw [(same a r u).2 i]
        exact ordinary _ _ _ _ (hf (some (w a u)) (w a (u + 1)) (r u)) i

end ProtectiveWithdrawal.Cards
