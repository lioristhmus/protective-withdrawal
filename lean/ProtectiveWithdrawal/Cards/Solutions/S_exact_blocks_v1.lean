module

public import ProtectiveWithdrawal.Cards.Theorems.T_exact_blocks
public import ProtectiveWithdrawal.Cards.Theorems.T_realize
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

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

/-- Keep the realized ordinary work. Use the original return reservations
after an idle first block for returns. -/
private def replaceBack (T t : ℕ) (x y : PWDay k) : PWDay k :=
  (x.holder, x.first, x.own, x.give, fun i => if t < T then 0 else y.back i)

private lemma replace_day {T t n : ℕ} {x y : PWDay k} (ok : PWDayOK 2 n y)
    (same : x.holder = y.holder ∧ x.first = y.first ∧
      ∀ i, x.own i ≤ y.own i ∧ x.give i ≤ y.give i ∧ x.back i ≤ y.back i)
    (noneGiven : ∀ i, y.give i = 0) :
    PWDayOK 2 n (replaceBack T t x y) := by
  obtain ⟨count, h, diag, rows, slots⟩ := ok
  have gives (i) : x.give i = 0 :=
    Nat.eq_zero_of_le_zero ((same.2.2 i).2.1.trans (noneGiven i).le)
  constructor
  · change (∑ i, x.first i) = n
    rw [same.2.1, count]
  by_cases early : t < T
  · refine ⟨fun _ _ => 0, fun _ => rfl, ?_, ?_⟩
    · intro i
      change (∑ _j : PWReader k, (0 : ℕ)) = x.give i + (if t < T then 0 else y.back i)
      simp [early, gives]
    · intro j
      change x.first j + x.own j + 2 * (∑ _i : PWReader k, (0 : ℕ)) ≤
        if j ∈ PWActive x.holder then 2 else 0
      rw [same.1, same.2.1, Finset.sum_const_zero, Nat.mul_zero, Nat.add_zero]
      exact (Nat.add_le_add_left (same.2.2 j).1 _).trans
        ((Nat.le_add_right _ _).trans (slots j))
  · refine ⟨h, diag, ?_, ?_⟩
    · intro i
      change (∑ j, h i j) = x.give i + (if t < T then 0 else y.back i)
      rw [rows, gives, noneGiven, ite_eq_right early]
    · intro j
      change x.first j + x.own j + 2 * (∑ i, h i j) ≤
        if j ∈ PWActive x.holder then 2 else 0
      rw [same.1, same.2.1]
      exact (Nat.add_le_add_right (Nat.add_le_add_left (same.2.2 j).1 _) _).trans (slots j)

/-- Realize the ordinary queue once. The same causal replacement of
return counts on all streams meets both deadlines on every legal play. -/
theorem S_exact_blocks_v1 (realize : T_realize) : T_exact_blocks := by
  unfold T_exact_blocks
  intro k g L A B rate D T ht hd p hp blocks
  obtain ⟨x, hx, same⟩ := realize k 2 g (some L) A B rate D (by omega) p hp
  let q : PWTaskPolicy k := fun a r t => replaceBack T t (x a r t) (p a r t)
  have offered (a r : PWStream k) (ho : PWOffered r (q a r)) : PWOffered r (p a r) := by
    intro t i hi
    rw [← (same a r t).2.1]
    exact ho t i hi
  have ret (a r : PWStream k) (ha : PWLegal g Finset.univ a) (hr : PWLegal L Finset.univ r)
      (ho : PWOffered r (q a r)) (i : PWReader k) :
      PWExact (2 * T - 1) (PWReturned r i) (fun t => (q a r t).back i) := by
    apply returns_exact ht
    · intro u hu
      exact ite_eq_left hu
    · intro j
      refine Eq.trans ?_ ((blocks a r ha hr (offered a r ho)).2 j i)
      apply Finset.sum_congr rfl
      intro u _
      exact ite_eq_right (show ¬ (j + 1) * T + u < T by rw [Nat.succ_mul]; omega)
  refine ⟨q, ⟨?_, ?_⟩, ret⟩
  · intro a b r s t ha hr
    dsimp only [q]
    rw [hx.1 a b r s t ha hr, hp.1 a b r s t ha hr]
  · intro a r ha hr ho
    have hop := offered a r ho
    obtain ⟨honor, loads, _, queues⟩ := hx.2 a r ha hr ho
    refine ⟨honor, loads, ?_, ?_⟩
    · intro t
      exact replace_day ((hp.2 a r ha hr hop).2.2.1 t) (same a r t) ((blocks a r ha hr hop).1 t)
    · intro i
      have h := ret a r ha hr ho i
      exact ⟨⟨h.1, fun b => (h.2 b).trans (prefix_mono _ (Nat.add_le_add_left hd b))⟩,
        (queues i).2⟩

end ProtectiveWithdrawal.Cards
