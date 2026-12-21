module

public import ProtectiveWithdrawal.Cards.Theorems.T_pair_cost
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k a r : ℕ}

-- Test the two positions in the first block to recover the indices.
private lemma pairUnique (hg : 2 * a + 1 ≤ 2 * k + 1)
    {j h u v : ℕ} (hj : j ≤ h) (hh : h < a)
    (he : PWPair k a j h = PWPair k a u v) : j = u ∧ h = v := by
  have mem (x : ℕ) (hx : x < 2 * a + 1) (hs : x = 2 * j ∨ x = 2 * h + 1) :
      x = 2 * a ∨ x = 2 * u ∨ x = 2 * v + 1 := by
    let e : PWReader k := ⟨x, hx.trans_le hg⟩
    have hm : e.val % (2 * a + 1) = x := Nat.mod_eq_of_lt hx
    have he' : e ∈ PWPair k a j h := by
      simp only [PWPair, Finset.mem_filter, Finset.mem_univ, true_and, hm]
      exact Or.inr hs
    rw [he] at he'
    simpa only [PWPair, Finset.mem_filter, Finset.mem_univ, true_and, hm] using he'
  have heven := mem (2 * j) (by omega) (Or.inl rfl)
  have hodd := mem (2 * h + 1) (by omega) (Or.inr rfl)
  omega

private lemma pairCount (hg : 2 * a + 1 ≤ 2 * k + 1) :
    Nat.card {S : Finset (PWReader k) // ∃ j h : ℕ, j ≤ h ∧ h < a ∧ S = PWPair k a j h} =
      a * (a + 1) / 2 := by
  let f : (Σ h : Fin a, Fin (h.val + 1)) →
      {S : Finset (PWReader k) // ∃ j h : ℕ, j ≤ h ∧ h < a ∧ S = PWPair k a j h} :=
    fun ⟨h, j⟩ => ⟨PWPair k a j.val h.val, j.val, h.val, Nat.le_of_lt_succ j.isLt, h.isLt, rfl⟩
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨h, j⟩ ⟨v, u⟩ he
      have he' : PWPair k a j.val h.val = PWPair k a u.val v.val := congrArg Subtype.val he
      obtain ⟨hj, hh⟩ := pairUnique hg (Nat.le_of_lt_succ j.isLt) h.isLt he'
      have hv : h = v := Fin.ext hh
      subst v
      have hu : j = u := Fin.ext hj
      subst u
      rfl
    · rintro ⟨S, j, h, hj, hh, rfl⟩
      exact ⟨⟨⟨h, hh⟩, ⟨j, Nat.lt_succ_of_le hj⟩⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective f hb, Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) a]
  have hsum := Finset.sum_range_succ' (fun i => i) a
  rw [Nat.add_zero, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm] at hsum
  exact hsum.symm

private def residue (k a v : ℕ) : Finset (PWReader k) :=
  Finset.univ.filter fun e : PWReader k => e.val % (2 * a + 1) = v

-- The quotient by block length enumerates a fixed residue class.
private lemma residueCard (hn : 2 * k + 1 = r * (2 * a + 1))
    (v : ℕ) (hv : v < 2 * a + 1) : (residue k a v).card = r := by
  let g := 2 * a + 1
  have hg : 0 < g := Nat.succ_pos _
  change v < g at hv
  change 2 * k + 1 = r * g at hn
  refine Eq.trans ?_ (Finset.card_range r)
  refine Finset.card_bij (fun e _ => e.val / g) ?_ ?_ ?_
  · intro e _
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hg).mpr (hn ▸ e.isLt))
  · intro e he f hf hq
    have he' : e.val % g = v := (Finset.mem_filter.mp he).2
    have hf' : f.val % g = v := (Finset.mem_filter.mp hf).2
    apply Fin.ext
    calc
      e.val = e.val % g + g * (e.val / g) := (Nat.mod_add_div _ _).symm
      _ = f.val % g + g * (f.val / g) := by rw [he', hf', hq]
      _ = f.val := Nat.mod_add_div _ _
  · intro b hb
    have hlt : v + g * b < 2 * k + 1 := by
      calc
        v + g * b < g + g * b := Nat.add_lt_add_right hv _
        _ = g * (b + 1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ g * r := Nat.mul_le_mul_left _ (Finset.mem_range.mp hb)
        _ = 2 * k + 1 := (Nat.mul_comm _ _).trans hn.symm
    refine ⟨⟨v + g * b, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change (v + g * b) % g = v
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    · change (v + g * b) / g = b
      rw [Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hv, Nat.zero_add]

private lemma deptCost (hn : 2 * k + 1 = r * (2 * a + 1))
    {j h i : ℕ} (hj : j ≤ h) (hh : h < a) (hi : i < a) :
    ((PWPair k a j h) ∩ (PWDept k a i)).card =
      (if i = j then r else 0) + (if i = h then r else 0) := by
  have hset : PWPair k a j h ∩ PWDept k a i =
      (if i = j then residue k a (2 * j) else ∅) ∪
      (if i = h then residue k a (2 * h + 1) else ∅) := by
    ext e
    split_ifs <;>
      simp only [PWPair, PWDept, residue, Finset.mem_inter, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        or_false, false_or, iff_false] <;> omega
  have hd : Disjoint (residue k a (2 * j)) (residue k a (2 * h + 1)) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    have := (Finset.mem_filter.mp he).2
    have := (Finset.mem_filter.mp hf).2
    omega
  rw [hset]
  have heven := residueCard hn (2 * j) (by omega)
  have hodd := residueCard hn (2 * h + 1) (by omega)
  split_ifs <;> simp [Finset.card_union_of_disjoint hd, heven, hodd]

theorem S_pair_cost_v1 : T_pair_cost := by
  intro k a r _ _ hr _ hn
  have hg : 2 * a + 1 ≤ 2 * k + 1 := by
    rw [hn]
    exact Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨pairCount hg, fun _ _ hj hh _ hi => deptCost hn hj hh hi⟩

end ProtectiveWithdrawal.Cards
