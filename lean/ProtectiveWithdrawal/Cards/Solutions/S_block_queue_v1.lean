module

public import ProtectiveWithdrawal.Cards.Theorems.T_block_queue
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private def win (f : ℕ → ℕ) (a b : ℕ) : ℕ :=
  ∑ t ∈ Finset.Ico a b, f t

private def block (T : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ u ∈ Finset.range T, f (j * T + u)

private lemma win_mono (f : ℕ → ℕ) {a b c d : ℕ} (ha : c ≤ a) (hb : b ≤ d) :
    win f a b ≤ win f c d := by
  apply Finset.sum_le_sum_of_subset
  intro t ht
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp ht
  exact Finset.mem_Ico.mpr ⟨ha.trans h₁, lt_of_lt_of_le h₂ hb⟩

private lemma win_empty (f : ℕ → ℕ) {a b : ℕ} (h : b ≤ a) : win f a b = 0 := by
  rw [win, Finset.Ico_eq_empty_of_le h, Finset.sum_empty]

private lemma win_split (f : ℕ → ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    win f a b + win f b c = win f a c :=
  Finset.sum_Ico_consecutive f hab hbc

/-- A cut outside the interval still gives an upper bound. -/
private lemma win_cut (f : ℕ → ℕ) (a b c : ℕ) :
    win f a c ≤ win f a b + win f b c := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact (win_split f hab hbc).ge
    · exact (win_mono f le_rfl hcb).trans (Nat.le_add_right _ _)
  · exact (win_mono f hba le_rfl).trans (Nat.le_add_left _ _)

private lemma locate {T : ℕ} (ht : 0 < T) (a : ℕ) :
    ∃ u, u * T ≤ a ∧ a < (u + 1) * T := by
  refine ⟨a / T, Nat.div_mul_le_self a T, ?_⟩
  rw [Nat.mul_comm]
  exact Nat.lt_mul_div_succ a ht

private lemma win_block (T : ℕ) (f : ℕ → ℕ) (u : ℕ) :
    win f (u * T) ((u + 1) * T) = block T f u := by
  rw [win, Finset.sum_Ico_eq_sum_range, Nat.succ_mul, Nat.add_sub_cancel_left]
  rfl

private lemma win_blocks (T : ℕ) (f : ℕ → ℕ) {u v : ℕ} (h : u ≤ v) :
    win f (u * T) (v * T) = ∑ j ∈ Finset.Ico u v, block T f j := by
  induction v, h using Nat.le_induction with
  | base => simp [win]
  | succ v huv ih =>
    rw [Finset.sum_Ico_succ_top huv, ← ih, ← win_block]
    exact (win_split f (Nat.mul_le_mul_right T huv)
      (Nat.mul_le_mul_right T (Nat.le_succ v))).symm

private lemma win_next (T : ℕ) (f : ℕ → ℕ) {u v : ℕ} (h : u ≤ v) :
    win f ((u + 1) * T) ((v + 1) * T) =
      ∑ j ∈ Finset.Ico u v, block T f (j + 1) := by
  rw [Finset.sum_Ico_add', win_blocks T f (Nat.succ_le_succ h)]

/-- Round outward to complete blocks. Shifting every block one step
forward fits the reservations strictly after a and before b+D. -/
private lemma returns_cover {T D : ℕ} (ht : 0 < T) (hd : 2 * T ≤ D)
    {R H : ℕ → ℕ} (h : ∀ j, block T H (j + 1) = block T R j) :
    PWCover D R H := by
  intro a b hab
  obtain ⟨u, hu, hu'⟩ := locate ht a
  obtain ⟨v, hv, hv'⟩ := locate ht b
  have huv : u ≤ v + 1 := by
    by_contra hn
    have := Nat.mul_le_mul_right T (le_of_not_ge hn)
    omega
  calc
    win R a b ≤ win R (u * T) ((v + 1) * T) := win_mono R hu hv'.le
    _ = win H ((u + 1) * T) ((v + 1 + 1) * T) := by
      rw [win_blocks T R huv, win_next T H huv]
      exact Finset.sum_congr rfl fun j _ => (h j).symm
    _ ≤ win H (a + 1) (b + D) := by
      apply win_mono H hu'
      rw [Nat.succ_mul, Nat.succ_mul]
      omega

/-- At least q complete blocks fit after b in (q+1)T dates. -/
private lemma service_window {T : ℕ} (ht : 0 < T) {S : ℕ → ℕ}
    (h : ∀ j, 1 ≤ block T S j) (q b : ℕ) :
    q ≤ win S b (b + (q + 1) * T) := by
  obtain ⟨v, hv, hv'⟩ := locate ht b
  have hvq : v + 1 ≤ v + (q + 1) := by omega
  calc
    q = ∑ _j ∈ Finset.Ico (v + 1) (v + (q + 1)), (1 : ℕ) := by
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      omega
    _ ≤ ∑ j ∈ Finset.Ico (v + 1) (v + (q + 1)), block T S j :=
      Finset.sum_le_sum fun j _ => h j
    _ = win S ((v + 1) * T) ((v + (q + 1)) * T) := (win_blocks T S hvq).symm
    _ ≤ win S b (b + (q + 1) * T) := by
      apply win_mono S hv'.le
      rw [Nat.add_mul]
      exact Nat.add_le_add_right hv _

/-- At a left endpoint a pick the first source block k to which alternation
will be applied. Before its target block there are at most e doubles to
charge, and no return from the source interval has been missed. -/
private def left_bound (T e : ℕ) (z R : ℕ → ℕ) : Prop :=
  ∀ a, ∃ k, win z a ((k + 1) * T) ≤ e ∧ win R (k * T) a = 0

private lemma two_edges {T m : ℕ} {z : ℕ → ℕ} (ht : 0 < T)
    (hz : ∀ j, block T z j ≤ m) (R : ℕ → ℕ) : left_bound T (2 * m) z R := by
  intro a
  obtain ⟨u, hu, hu'⟩ := locate ht a
  refine ⟨u + 1, ?_, win_empty R hu'.le⟩
  have h₁ := (win_mono z hu (le_refl ((u + 1) * T))).trans
    ((win_block T z u).le.trans (hz u))
  have h₂ := (win_block T z (u + 1)).le.trans (hz (u + 1))
  have := win_cut z a ((u + 1) * T) ((u + 1 + 1) * T)
  omega

private lemma one_edge {T m : ℕ} {z R : ℕ → ℕ} (ht : 0 < T)
    (hz : ∀ j, block T z j ≤ m)
    (hfirst : ∀ j u, u < T → 0 < z (j * T + u) → ∀ v < u, R (j * T + v) = 0) :
    left_bound T m z R := by
  intro a
  obtain ⟨u, hu, hu'⟩ := locate ht a
  by_cases h : ∃ t, a ≤ t ∧ t < (u + 1) * T ∧ 0 < z t
  · obtain ⟨t, hat, ht', hzt⟩ := h
    refine ⟨u, (win_mono z hu le_rfl).trans ((win_block T z u).le.trans (hz u)), ?_⟩
    apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨hs₁, hs₂⟩ := Finset.mem_Ico.mp hs
    rw [Nat.succ_mul] at ht'
    have he := hfirst u (t - u * T) (by omega)
      (by rw [Nat.add_sub_of_le (hu.trans hat)]; exact hzt) (s - u * T) (by omega)
    rw [Nat.add_sub_of_le hs₁] at he
    exact he
  · refine ⟨u + 1, ?_, win_empty R hu'.le⟩
    have h₀ : win z a ((u + 1) * T) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht'
      obtain ⟨hat, htu⟩ := Finset.mem_Ico.mp ht'
      exact Nat.eq_zero_of_not_pos fun hp => h ⟨t, hat, htu, hp⟩
    have h₁ := (win_block T z (u + 1)).le.trans (hz (u + 1))
    have := win_cut z a ((u + 1) * T) ((u + 1 + 1) * T)
    omega

private lemma doubles_bound {T n e : ℕ} {z R : ℕ → ℕ} (ht : 0 < T)
    (hedge : left_bound T e z R)
    (halt : ∀ a b, a ≤ b →
      2 * (∑ j ∈ Finset.Ico a b, block T z (j + 1)) ≤
        (∑ j ∈ Finset.Ico a b, block T R j) + (n - 1)) (a b : ℕ) :
    2 * win z a b ≤ win R a b + 2 * e + (n - 1) := by
  obtain ⟨k, he, hr⟩ := hedge a
  obtain ⟨v, hv, hv'⟩ := locate ht b
  have htail : 2 * win z ((k + 1) * T) ((v + 1) * T) ≤
      win R (k * T) (v * T) + (n - 1) := by
    rcases le_total k v with hkv | hvk
    · rw [win_next T z hkv, win_blocks T R hkv]
      exact halt k v hkv
    · rw [win_empty z (Nat.mul_le_mul_right T (Nat.succ_le_succ hvk)), Nat.mul_zero]
      exact Nat.zero_le _
  have hz := (win_mono z (le_refl a) hv'.le).trans
    (win_cut z a ((k + 1) * T) ((v + 1) * T))
  have hr' := (win_mono R (le_refl (k * T)) hv).trans (win_cut R (k * T) a b)
  omega

/-- The lost service at the first date costs at most one. The final q
reservations then absorb every possible excess in the arrival interval. -/
private lemma ordinary_cover {D q e n : ℕ} {A S R z : ℕ → ℕ}
    (hd : 0 < D) (hq : 2 * e + (n - 1) + 1 ≤ q)
    (hday : ∀ t, A t + R t ≤ S t + 2 * z t) (hs : ∀ t, S t ≤ 1)
    (hbound : ∀ a b, 2 * win z a b ≤ win R a b + 2 * e + (n - 1))
    (hfuture : ∀ b, q ≤ win S b (b + D)) : PWCover D A S := by
  intro a b hab
  have hsum : win A a b + win R a b ≤ win S a b + 2 * win z a b := by
    unfold win
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => hday t
  have hservice : win S a b + win S b (b + D) = S a + win S (a + 1) (b + D) :=
    (win_split S hab (Nat.le_add_right _ _)).trans
      (Finset.sum_eq_sum_Ico_succ_bot (by omega : a < b + D) S)
  change win A a b ≤ win S (a + 1) (b + D)
  have := hs a
  have := hbound a b
  have := hfuture b
  omega

/-- Charge at most two edge blocks, or one under the first-shift condition.
The alternation estimate controls all other doubles. Shift the reservations
for returns one block forward independently of the ordinary queue. -/
theorem S_block_queue_v1 : T_block_queue := by
  unfold T_block_queue
  intro T m n ht hn A S R H z G hday hs hzero hpair halt
  have hz : ∀ j, block T z j ≤ m := by
    intro j
    cases j with
    | zero => exact hzero.le.trans (Nat.zero_le m)
    | succ j => exact (hpair j).2
  have hr : ∀ j, block T H (j + 1) = block T R j := fun j => (hpair j).1
  constructor
  · intro hnorm D
    have hd : 2 * T ≤ D := Nat.mul_le_mul_right T (by omega : 2 ≤ 4 * m + n + 1)
    have hp : 0 < D := by omega
    refine ⟨returns_cover ht hd hr, ?_⟩
    exact ordinary_cover (n := n) (e := 2 * m) (q := 4 * m + n) hp (by omega) hday hs
      (doubles_bound (n := n) ht (two_edges ht hz R) halt)
      (service_window ht hnorm (4 * m + n))
  · intro ht10 hm hn5 hfirst hseven
    refine ⟨returns_cover ht (by omega : 2 * T ≤ 24) hr, ?_⟩
    exact ordinary_cover (n := n) (e := m) (q := 7) (by omega : 0 < 24) (by omega)
      hday hs (doubles_bound (n := n) ht (one_edge ht hz hfirst) halt) hseven

end ProtectiveWithdrawal.Cards
