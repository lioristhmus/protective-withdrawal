module

public import ProtectiveWithdrawal.Cards.Theorems.T_queue_sizes
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Start afresh at the last round with an unused slot. -/
private lemma last_idle {A S q : ℕ → ℕ} (hzero : q 0 = 0)
    (hstep : ∀ t, q (t + 1) = q t - S t + A t) (hs : ∀ t, S t ≤ 1) (t : ℕ) :
    ∃ a ≤ t, q t + (∑ j ∈ Finset.Ico a t, S j) ≤
      1 + ∑ j ∈ Finset.Ico a t, A j := by
  induction t with
  | zero => exact ⟨0, le_rfl, by simp [hzero]⟩
  | succ t ih =>
    by_cases h : S t ≤ q t
    · obtain ⟨a, ha, hi⟩ := ih
      refine ⟨a, Nat.le_succ_of_le ha, ?_⟩
      rw [hstep, Finset.sum_Ico_succ_top ha, Finset.sum_Ico_succ_top ha]
      omega
    · refine ⟨t, Nat.le_succ _, ?_⟩
      rw [hstep, Finset.sum_Ico_succ_top le_rfl, Finset.sum_Ico_succ_top le_rfl]
      have := hs t
      simp only [Finset.Ico_self, Finset.sum_empty]
      omega

private def total (f : ℕ → ℕ) (t : ℕ) := ∑ s ∈ Finset.range t, f s

private def groupSum (T : ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  ∑ u ∈ Finset.range T, f (j * T + u)

private lemma interval_total (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    total f a + (∑ t ∈ Finset.Ico a b, f t) = total f b :=
  Finset.sum_range_add_sum_Ico f h

private lemma total_mono (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    total f a ≤ total f b := by
  have := interval_total f h
  omega

private lemma block_step (T : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    total f ((j + 1) * T) = total f (j * T) + groupSum T f j := by
  rw [Nat.succ_mul, total, Finset.sum_range_add]
  rfl

private lemma blocks_total (T : ℕ) (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    total f (a * T) + (∑ j ∈ Finset.Ico a b, groupSum T f j) = total f (b * T) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ← Nat.add_assoc, ih, block_step]

private lemma bracket {T : ℕ} (ht : 0 < T) (a : ℕ) :
    ∃ u, u * T ≤ a ∧ a < (u + 1) * T :=
  ⟨a / T, Nat.div_mul_le_self a T, by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ a ht⟩

/-- Choose the first source k for alternation. In the sharper case either
the cut misses no return in its block, or no double remains in that block. -/
private lemma choose_source {T m : ℕ} {z R : ℕ → ℕ} (ht : 0 < T)
    (hz : ∀ j, groupSum T z j ≤ m) (a : ℕ) :
    let cut := fun e => ∃ k, total R a ≤ total R (k * T) ∧
      total z ((k + 1) * T) ≤ total z a + e
    cut (2 * m) ∧
    ((∀ j u, u < T → 0 < z (j * T + u) → ∀ v < u, R (j * T + v) = 0) → cut m) := by
  intro cut
  obtain ⟨u, hu, hu'⟩ := bracket ht a
  have hz₁ : total z ((u + 1) * T) ≤ total z a + m := by
    rw [block_step]
    exact Nat.add_le_add (total_mono z hu) (hz u)
  have hz₂ := hz (u + 1)
  constructor
  · refine ⟨u + 1, total_mono R hu'.le, ?_⟩
    rw [block_step]
    omega
  intro hfirst
  by_cases hd : ∃ t, a ≤ t ∧ t < (u + 1) * T ∧ 0 < z t
  · obtain ⟨t, hat, ht', hzt⟩ := hd
    refine ⟨u, ?_, hz₁⟩
    have hr : (∑ s ∈ Finset.Ico (u * T) a, R s) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      obtain ⟨hs₁, hs₂⟩ := Finset.mem_Ico.mp hs
      rw [Nat.succ_mul] at ht'
      have he := hfirst u (t - u * T) (by omega)
        (by rw [Nat.add_sub_of_le (hu.trans hat)]; exact hzt) (s - u * T) (by omega)
      rwa [Nat.add_sub_of_le hs₁] at he
    have := interval_total R hu
    omega
  · refine ⟨u + 1, total_mono R hu'.le, ?_⟩
    have hn : (∑ t ∈ Finset.Ico a ((u + 1) * T), z t) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht'
      obtain ⟨hat, htu⟩ := Finset.mem_Ico.mp ht'
      exact Nat.eq_zero_of_not_pos fun hp => hd ⟨t, hat, htu, hp⟩
    have := interval_total z hu'.le
    rw [block_step]
    omega

/-- Complete the block containing the right endpoint for doubles, but
count returns only up to the start of that block. -/
private lemma interval_excess {T n e : ℕ} {A S R z : ℕ → ℕ} (ht : 0 < T)
    (hday : ∀ t, A t + R t ≤ S t + 2 * z t)
    (halt : ∀ a b, a ≤ b →
      2 * (∑ j ∈ Finset.Ico a b, groupSum T z (j + 1)) ≤
        (∑ j ∈ Finset.Ico a b, groupSum T R j) + (n - 1))
    (hcut : ∀ a, ∃ k, total R a ≤ total R (k * T) ∧
      total z ((k + 1) * T) ≤ total z a + e) (a b : ℕ) (hab : a ≤ b) :
    (∑ t ∈ Finset.Ico a b, A t) ≤ (∑ t ∈ Finset.Ico a b, S t) + (2 * e + (n - 1)) := by
  have hsum : (∑ t ∈ Finset.Ico a b, A t) + (∑ t ∈ Finset.Ico a b, R t) ≤
      (∑ t ∈ Finset.Ico a b, S t) + 2 * ∑ t ∈ Finset.Ico a b, z t := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => hday t
  obtain ⟨k, hr, hz⟩ := hcut a
  obtain ⟨v, hv, hv'⟩ := bracket ht b
  have hR := interval_total R hab
  have hZ := interval_total z hab
  have hb := total_mono z hv'.le
  rcases le_total k v with hkv | hvk
  · have ha := halt k v hkv
    rw [Finset.sum_Ico_add'] at ha
    have h₁ := blocks_total T z (Nat.add_le_add_right hkv 1)
    have h₂ := blocks_total T R hkv
    have h₃ := total_mono R hv
    omega
  · have := total_mono z (Nat.mul_le_mul_right T (Nat.add_le_add_right hvk 1))
    omega

/-- Apply the last-idle estimate with the two possible boundary charges. -/
theorem S_queue_sizes_v1 : T_queue_sizes := by
  unfold T_queue_sizes
  intro A S q hzero hstep hs
  have bound : ∀ C : ℕ, (∀ a b, a ≤ b →
      (∑ t ∈ Finset.Ico a b, A t) ≤ (∑ t ∈ Finset.Ico a b, S t) + C) →
      ∀ t, q t ≤ C + 1 := by
    intro C h t
    obtain ⟨a, ha, hi⟩ := last_idle hzero hstep hs t
    have := h a t ha
    omega
  refine ⟨bound, ?_⟩
  intro T m n ht hn R z G hday hz halt
  have cut := choose_source (R := R) (m := m) ht hz
  constructor
  · intro t
    have := bound _ (interval_excess (n := n) (e := 2 * m) ht hday halt
      (fun a => (cut a).1)) t
    omega
  · intro _ht10 hm hn5 hfirst t
    have := bound _ (interval_excess (n := n) (e := m) ht hday halt
      (fun a => (cut a).2 hfirst)) t
    omega

end ProtectiveWithdrawal.Cards
