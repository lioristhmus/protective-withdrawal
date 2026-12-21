module

public import ProtectiveWithdrawal.Cards.Theorems.T_pairing
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {n : ℕ}

-- m i j records whether i was last selected in the pair with j.
private def Memory (n : ℕ) :=
  {m : Fin n → Fin n → ℕ // ∀ i j, m i j + m j i = if i = j then 0 else 1}

private def initial (n : ℕ) : Memory n :=
  ⟨fun i j => if i < j then 1 else 0, by
    intro i j
    dsimp only
    split <;> split <;> split <;> omega⟩

private def score (m : Memory n) (i : Fin n) : ℕ := ∑ j, m.val i j

private def unitAt (x i : Fin n) : ℕ := if i = x then 1 else 0

private lemma unitTotal (x : Fin n) : (∑ i, unitAt x i) = 1 := by
  simp [unitAt]

private lemma scoreBound (m : Memory n) (i : Fin n) : score m i ≤ n - 1 := by
  have h : (∑ j, (m.val i j + unitAt i j)) ≤ ∑ _ : Fin n, (1 : ℕ) := by
    apply Finset.sum_le_sum
    intro j _
    have e := m.property i j
    by_cases hj : j = i
    · subst j
      simp [unitAt] at e ⊢
      omega
    · simp [unitAt, hj, Ne.symm hj] at e ⊢
      omega
  rw [Finset.sum_add_distrib, unitTotal, Finset.sum_const, Finset.card_fin,
    Nat.nsmul_eq_mul, Nat.mul_one] at h
  unfold score
  omega

-- Give the double to x after y won their preceding encounter.
private lemma reversePair (m : Memory n) (x y : Fin n) (hne : x ≠ y)
    (hxy : m.val x y = 0) :
    ∃ m' : Memory n, ∀ i, score m' i + unitAt y i = score m i + unitAt x i := by
  have hyx : m.val y x = 1 := by
    simpa [hne, hxy] using m.property x y
  let t (i j : Fin n) :=
    if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then m.val j i else m.val i j
  have valid : ∀ i j, t i j + t j i = if i = j then 0 else 1 := by
    intro i j
    have hs : ((j = x ∧ i = y) ∨ (j = y ∧ i = x)) ↔
        ((i = x ∧ j = y) ∨ (i = y ∧ j = x)) :=
      ⟨fun h => h.elim (fun p => Or.inr p.symm) (fun p => Or.inl p.symm),
       fun h => h.elim (fun p => Or.inr p.symm) (fun p => Or.inl p.symm)⟩
    unfold t
    simp only [hs]
    split
    · exact (Nat.add_comm _ _).trans (m.property i j)
    · exact m.property i j
  refine ⟨⟨t, valid⟩, fun i => ?_⟩
  have h : (∑ j, (t i j + (if j = x then unitAt y i else 0))) =
      ∑ j, (m.val i j + (if j = y then unitAt x i else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hx : j = x
    · subst j
      by_cases hi : i = y
      · subst i
        simp [t, unitAt, hxy, hyx, hne]
      · simp [t, unitAt, hne, hi]
    · by_cases hy : j = y
      · subst j
        by_cases hi : i = x
        · subst i
          simp [t, unitAt, hxy, hyx, hx]
        · simp [t, unitAt, hx, hi]
      · simp [t, hx, hy]
  change (∑ j, t i j) + unitAt y i = (∑ j, m.val i j) + unitAt x i
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

private lemma onePair (m : Memory n) (x y : Fin n) :
    ∃ (z : Fin n) (m' : Memory n), ∀ i,
      unitAt z i ≤ unitAt x i + unitAt y i ∧
      2 * unitAt z i + score m i = unitAt x i + unitAt y i + score m' i := by
  by_cases he : x = y
  · subst y
    exact ⟨x, m, fun i => by omega⟩
  by_cases h : m.val x y = 0
  · obtain ⟨m', hm⟩ := reversePair m x y he h
    exact ⟨x, m', fun i => by have := hm i; omega⟩
  · have hy : m.val y x = 0 := by
      have hsum := m.property x y
      rw [ite_eq_right he] at hsum
      omega
    obtain ⟨m', hm⟩ := reversePair m y x (Ne.symm he) hy
    exact ⟨y, m', fun i => by have := hm i; omega⟩

private lemma takeOne (r : Fin n → ℕ) (pos : 0 < ∑ i, r i) :
    ∃ (x : Fin n) (s : Fin n → ℕ), (∀ i, r i = s i + unitAt x i) ∧
      (∑ i, r i) = (∑ i, s i) + 1 := by
  have ex : ∃ x, 0 < r x := by
    by_contra no
    have zero : ∀ x, r x = 0 := fun x => Nat.eq_zero_of_not_pos (fun h => no ⟨x, h⟩)
    simp [zero] at pos
  obtain ⟨x, hx⟩ := ex
  let s i := r i - unitAt x i
  have hs : ∀ i, r i = s i + unitAt x i := by
    intro i
    unfold s unitAt
    split <;> subst_vars <;> omega
  refine ⟨x, s, hs, ?_⟩
  calc
    _ = ∑ i, (s i + unitAt x i) := Finset.sum_congr rfl fun i _ => hs i
    _ = _ := by rw [Finset.sum_add_distrib, unitTotal]

-- Processing a singleton requires no change to the memory.
private lemma block (m : Memory n) (r : Fin n → ℕ) :
    ∃ p : (Fin n → ℕ) × Memory n,
      ((∀ i, p.1 i ≤ r i) ∧ (∑ i, p.1 i) = (∑ i, r i) / 2) ∧
        ∀ i, 2 * p.1 i + score m i ≤ r i + score p.2 i := by
  generalize hsize : (∑ i, r i) = k
  induction k using Nat.strongRecOn generalizing r m with
  | ind k ih =>
    by_cases small : k < 2
    · refine ⟨(fun _ => 0, m), ⟨fun i => Nat.zero_le _, ?_⟩, fun i => ?_⟩
      · simp only [Finset.sum_const_zero]
        omega
      · dsimp only
        omega
    obtain ⟨x, s, hx, sx⟩ := takeOne r (by omega)
    obtain ⟨y, u, hy, sy⟩ := takeOne s (by omega)
    obtain ⟨z, m', hz⟩ := onePair m x y
    obtain ⟨⟨b, last⟩, ⟨hb, total⟩, balance⟩ := ih (∑ i, u i) (by omega) m' u rfl
    dsimp only at hb total balance
    refine ⟨(fun i => b i + unitAt z i, last), ⟨?_, ?_⟩, ?_⟩
    · intro i
      dsimp only
      have := hb i
      have := (hz i).1
      rw [hx i, hy i]
      omega
    · dsimp only
      rw [Finset.sum_add_distrib, unitTotal]
      omega
    · intro i
      dsimp only
      have := balance i
      have := (hz i).2
      rw [hx i, hy i]
      omega

/-- Fix a selection function on a single block and the preceding memory.
Iterate it on the source counts and telescope the scores from either endpoint. -/
theorem S_pairing_v1 : T_pairing := by
  unfold T_pairing
  intro n
  let step (m : Memory n) (r : Fin n → ℕ) := Classical.choose (block m r)
  let hist (r : ℕ → Fin n → ℕ) : ℕ → Memory n :=
    Nat.rec (motive := fun _ => Memory n) (initial n) fun j m => (step m (r j)).2
  let f (r : ℕ → Fin n → ℕ) (j : ℕ) := (step (hist r j) (r j)).1
  have nextHist (r : ℕ → Fin n → ℕ) (j : ℕ) :
      hist r (j + 1) = (step (hist r j) (r j)).2 := rfl
  refine ⟨f, ?_, fun r => ⟨fun j => (Classical.choose_spec (block (hist r j) (r j))).1, ?_⟩⟩
  · intro r r' j same
    have past : hist r j = hist r' j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [nextHist, nextHist, ih (fun u hu => same u (by omega)), same j (by omega)]
    unfold f
    rw [past, same j le_rfl]
  · intro i a b hab
    have single (j : ℕ) :
        2 * f r j i + score (hist r j) i ≤ r j i + score (hist r (j + 1)) i :=
      (Classical.choose_spec (block (hist r j) (r j))).2 i
    have bound :
        2 * (∑ j ∈ Finset.Ico a b, f r j i) + score (hist r a) i ≤
          (∑ j ∈ Finset.Ico a b, r j i) + score (hist r b) i := by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b h ih =>
        rw [Finset.sum_Ico_succ_top h, Finset.sum_Ico_succ_top h]
        have := single b
        omega
    have := scoreBound (hist r b) i
    omega

end ProtectiveWithdrawal.Cards
