module

public import ProtectiveWithdrawal.Cards.Theorems.T_spread_load
public import ProtectiveWithdrawal.Cards.Theorems.T_interval
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- The same argument works with either endpoint fixed. The odd distances
-- are in bijection with range k by d ↦ d / 2, with inverse j ↦ 2j + 1.
private lemma countOddDistances {k : ℕ} (D : Fin (2 * k + 1) → ℕ)
    (hbound : ∀ e, D e < 2 * k + 1) (hinj : Function.Injective D) :
    (Finset.univ.filter fun e => D e % 2 = 1).card = k := by
  let F (e : Fin (2 * k + 1)) : Fin (2 * k + 1) := ⟨D e, hbound e⟩
  have hf : Function.Injective F := fun _ _ h => hinj (congrArg Fin.val h)
  refine Eq.trans ?_ (Finset.card_range k)
  refine Finset.card_bij (fun e _ => D e / 2) ?_ ?_ ?_
  · intro e he
    have := (Finset.mem_filter.mp he).2
    have := hbound e
    exact Finset.mem_range.mpr (by omega)
  · intro e he f hf' h
    have he' := (Finset.mem_filter.mp he).2
    have hf'' := (Finset.mem_filter.mp hf').2
    apply hinj
    omega
  · intro j hj
    have := Finset.mem_range.mp hj
    obtain ⟨e, he⟩ := Finite.surjective_of_injective hf ⟨2 * j + 1, by omega⟩
    have hd : D e = 2 * j + 1 := congrArg Fin.val he
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by omega⟩

-- Sum M b ≤ M a + 4 over a in E and b outside E, keeping all
-- subtractions out of the natural-number arithmetic.
private lemma sumAcross {k : ℕ} (E : Finset (Fin (2 * k + 1))) (hE : E.card = k)
    (M : Fin (2 * k + 1) → ℕ) (hM : ∀ b a, M b ≤ M a + 4) :
    k * (∑ e, M e) ≤ (2 * k + 1) * (∑ a ∈ E, M a) + 4 * k * (k + 1) := by
  have hC : Eᶜ.card = k + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hE]
    omega
  have perName (b) : k * M b ≤ (∑ a ∈ E, M a) + k * 4 := by
    have h : (∑ _a ∈ E, M b) ≤ ∑ a ∈ E, (M a + 4) :=
      Finset.sum_le_sum fun a _ => hM b a
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, hE] using h
  have pairs : k * (∑ b ∈ Eᶜ, M b) ≤ (k + 1) * ((∑ a ∈ E, M a) + k * 4) := by
    have h : (∑ b ∈ Eᶜ, k * M b) ≤ ∑ _b ∈ Eᶜ, ((∑ a ∈ E, M a) + k * 4) :=
      Finset.sum_le_sum fun b _ => perName b
    simpa only [← Finset.mul_sum, Finset.sum_const, Nat.nsmul_eq_mul, hC] using h
  rw [← Finset.sum_add_sum_compl E M, Nat.mul_add]
  refine (Nat.add_le_add_left pairs _).trans_eq ?_
  rw [Nat.mul_add (k + 1), ← Nat.add_assoc, ← Nat.add_mul,
    show k + (k + 1) = 2 * k + 1 by omega, Nat.mul_comm k 4, Nat.mul_comm (k + 1) (4 * k)]

-- Take a consecutive block of d rounds from date s. Each count is an
-- actual sum over dates, and adding counts over a pool counts its dates.
private lemma intervalBound {k : ℕ} (holder : ℕ → Fin (2 * k + 1))
    (N : ℕ → Fin (2 * k + 1) → ℕ)
    (step : ∀ t e, N (t + 1) e = N t e + (if holder t = e then 1 else 0))
    (spread : ∀ t e f, N t e ≤ N t f + 2)
    (E : Finset (Fin (2 * k + 1))) (hE : E.card = k) (s d : ℕ) :
    k * d ≤ (2 * k + 1) * (∑ j ∈ Finset.range d, if holder (s + j) ∈ E then 1 else 0) +
      4 * k * (k + 1) := by
  let M (l : ℕ) (e : Fin (2 * k + 1)) :=
    ∑ j ∈ Finset.range l, if holder (s + j) = e then 1 else 0
  have shift (e l) : N (s + l) e = N s e + M l e := by
    induction l with
    | zero => simp [M]
    | succ l ih =>
      rw [Nat.add_succ, step, ih]
      simp only [M, Finset.sum_range_succ, Nat.add_assoc]
  have diff (b a) : M d b ≤ M d a + 4 := by
    have left := spread s a b
    have right := spread (s + d) b a
    rw [shift, shift] at right
    omega
  have pool (A : Finset (Fin (2 * k + 1))) :
      (∑ e ∈ A, M d e) = ∑ j ∈ Finset.range d, if holder (s + j) ∈ A then 1 else 0 := by
    unfold M
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq]
  have total : (∑ e, M d e) = d := by rw [pool]; simp
  have h := sumAcross E hE (M d) diff
  rw [total, pool E] at h
  exact h

/-- A difference of two prefix counts gives a spread of at most four
on any interval. Use the cross sum on a suffix attaining the load. -/
theorem S_spread_load_v1 (interval : T_interval) : T_spread_load := by
  unfold T_spread_load
  intro k _hk holder N dist _zero step spread
  let X : ℕ → Fin (2 * k + 1) → ℕ :=
    Nat.rec (motive := fun _ => Fin (2 * k + 1) → ℕ) (fun _ => 0)
      (fun t x i => x i + k - (if dist (holder t) i % 2 = 1 then 2 * k + 1 else 0))
  refine ⟨X, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro t i
  let E := Finset.univ.filter fun e => dist e i % 2 = 1
  have hE : E.card = k := by
    apply countOddDistances (fun e => dist e i)
    · intro e
      dsimp only [dist]
      split <;> omega
    · intro e f h
      apply Fin.ext
      dsimp only [dist] at h
      split_ifs at h <;> omega
  let rest (r : ℕ) := decide (holder r ∈ E)
  have update (r : ℕ) : X (r + 1) i = X r i + k - (if rest r then 2 * k + 1 else 0) := by
    simp only [rest, decide_eq_true_eq, E, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  unfold T_interval at interval
  obtain ⟨s, _, hs⟩ := (interval k (2 * k + 1) rest (fun r => X r i) rfl update t).2
  simp only [rest, decide_eq_true_eq] at hs
  have h := intervalBound holder N step spread E hE s (t - s)
  rw [hs] at h
  omega

end ProtectiveWithdrawal.Cards
