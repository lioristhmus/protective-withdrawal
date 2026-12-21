module

public import ProtectiveWithdrawal.Cards.Theorems.T_plan_count
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k a r : ℕ}

private lemma slotVal (hn : 2 * k + 1 = r * (2 * a + 1))
    (t : Fin r) (j : Fin a) {p : ℕ} (hp : p < 2) :
    (PWSlot k a t.val j.val p).val = t.val * (2 * a + 1) + (2 * j.val + p) := by
  change (t.val * (2 * a + 1) + 2 * j.val + p) % (2 * k + 1) = _
  rw [Nat.add_assoc]
  apply Nat.mod_eq_of_lt
  rw [hn]
  calc
    _ < (t.val + 1) * (2 * a + 1) := by rw [Nat.succ_mul t.val]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ t.isLt

private lemma slotResidue (hn : 2 * k + 1 = r * (2 * a + 1))
    (t : Fin r) (j : Fin a) {p : ℕ} (hp : p < 2) :
    (PWSlot k a t.val j.val p).val % (2 * a + 1) = 2 * j.val + p := by
  rw [slotVal hn t j hp, Nat.add_comm (t.val * _), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by omega)]

private lemma slotEq (hn : 2 * k + 1 = r * (2 * a + 1))
    (t u : Fin r) (j i : Fin a) (p q : ℕ) (hp : p < 2) (hq : q < 2) :
    PWSlot k a t.val j.val p = PWSlot k a u.val i.val q ↔ t = u ∧ j = i ∧ p = q := by
  constructor
  · intro h
    have off := slotResidue hn t j hp
    rw [h, slotResidue hn u i hq] at off
    have hv := slotVal hn t j hp
    rw [h, slotVal hn u i hq, off] at hv
    have htu := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (2 * a)) (Nat.add_right_cancel hv)
    exact ⟨Fin.ext htu.symm, Fin.ext (by omega), by omega⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private def block (k : ℕ) (c : PWPlan a r) (t : Fin r) : Finset (PWReader k) :=
  Finset.univ.image fun i : Fin 4 => PWSlot k a t.val (c (t, i)).val (i.val % 2)

private lemma selectedBlocks (hn : 2 * k + 1 = r * (2 * a + 1)) (c : PWPlan a r) :
    (PWSelected k c).card = ∑ t, (block k c t).card := by
  have cover : PWSelected k c = Finset.univ.biUnion (block k c) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨t, i⟩, _, hi⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩⟩
    · intro hx
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨(t, i), Finset.mem_univ _, hi⟩
  rw [cover]
  apply Finset.card_biUnion
  intro t _ u _ htu
  apply Finset.disjoint_left.mpr
  intro x ht hu
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu
  exact htu ((slotEq hn t u (c (t, i)) (c (u, j)) _ _
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).mp (hi.trans hj.symm)).1

private def pair (k : ℕ) (t : Fin r) (i j : Fin a) (p : ℕ) : Finset (PWReader k) :=
  {PWSlot k a t.val i.val p, PWSlot k a t.val j.val p}

private lemma pairMember (t : Fin r) (i j : Fin a) (p : ℕ) {x : PWReader k}
    (hx : x ∈ pair k t i j p) : ∃ l : Fin a, x = PWSlot k a t.val l.val p := by
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx
  exact hx.elim (fun h => ⟨i, h⟩) (fun h => ⟨j, h⟩)

private lemma pairCard (hn : 2 * k + 1 = r * (2 * a + 1))
    (t : Fin r) (i j : Fin a) (p : ℕ) (hp : p < 2) :
    (pair k t i j p).card + (if i = j then 1 else 0) = 2 := by
  by_cases h : i = j
  · subst j
    simp [pair]
  · rw [ite_eq_right h, Nat.add_zero]
    apply Finset.card_pair_eq_two_iff.mpr
    intro eq
    exact h ((slotEq hn t t i j p p hp hp).mp eq).2.1

private lemma blockPairs (k : ℕ) (c : PWPlan a r) (t : Fin r) :
    block k c t = pair k t (c (t, 0)) (c (t, 2)) 0 ∪
      pair k t (c (t, 1)) (c (t, 3)) 1 := by
  ext x
  simp only [block, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, pair,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases4 with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro ((rfl | rfl) | (rfl | rfl))
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩

private lemma blockCard (hn : 2 * k + 1 = r * (2 * a + 1)) (c : PWPlan a r) (t : Fin r) :
    (block k c t).card + (if c (t, 0) = c (t, 2) then 1 else 0) +
      (if c (t, 1) = c (t, 3) then 1 else 0) = 4 := by
  have sep : Disjoint (pair k t (c (t, 0)) (c (t, 2)) 0)
      (pair k t (c (t, 1)) (c (t, 3)) 1) := by
    apply Finset.disjoint_left.mpr
    intro x he ho
    obtain ⟨i, hi⟩ := pairMember t _ _ _ he
    obtain ⟨j, hj⟩ := pairMember t _ _ _ ho
    have h := ((slotEq hn t t i j 0 1 (by decide) (by decide)).mp (hi.symm.trans hj)).2.2
    omega
  rw [blockPairs, Finset.card_union_of_disjoint sep]
  have even := pairCard hn t (c (t, 0)) (c (t, 2)) 0 (by decide)
  have odd := pairCard hn t (c (t, 1)) (c (t, 3)) 1 (by decide)
  omega

/-- Recover the within-block offset by reduction, then the block number
by cancellation. Partition the selected names by block and parity and
restore one unit per coincident pair. -/
theorem S_plan_count_v1 : T_plan_count := by
  intro k a r _ _ _ _ hn
  refine ⟨slotEq hn, ?_, ?_, ?_⟩
  · intro t j i p hp
    simp only [PWDept, Finset.mem_filter, Finset.mem_univ, true_and, slotResidue hn t j hp,
      Fin.ext_iff]
    omega
  · intro t j p hp
    simp only [PWNames, Finset.mem_compl, PWOutside, Finset.mem_filter, Finset.mem_univ,
      true_and, slotResidue hn t j hp]
    omega
  · intro c
    rw [selectedBlocks hn]
    have total := congrArg (fun f : Fin r → ℕ => ∑ t, f t) (funext (blockCard hn c))
    simpa only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
      Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.mul_comm r 4] using total

end ProtectiveWithdrawal.Cards
