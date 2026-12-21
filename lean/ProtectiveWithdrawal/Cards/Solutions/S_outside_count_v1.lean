module

public import ProtectiveWithdrawal.Cards.Theorems.T_outside_count
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private def residue (k g x : ℕ) : Finset (PWReader k) :=
  Finset.univ.filter fun e => e.val % g = x

-- In a complete block decomposition, one residue is indexed by the block number.
private lemma residueCard {k g x r : ℕ} (hn : 2 * k + 1 = r * g) (hx : x < g) :
    (residue k g x).card = r := by
  have hg : 0 < g := by omega
  have bound (q : ℕ) (hq : q ∈ Finset.range r) : x + g * q < 2 * k + 1 := by
    have hm := Nat.mul_le_mul_left g (show q + 1 ≤ r from Finset.mem_range.mp hq)
    rw [Nat.mul_succ, Nat.mul_comm g r] at hm
    omega
  symm
  refine Eq.trans (Finset.card_range r).symm ?_
  refine Finset.card_bij (fun q hq => (⟨x + g * q, bound q hq⟩ : PWReader k)) ?_ ?_ ?_
  · intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change (x + g * q) % g = x
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]⟩
  · intro p _ q _ hpq
    have h : x + g * p = x + g * q := congrArg Fin.val hpq
    exact Nat.eq_of_mul_eq_mul_left hg (Nat.add_left_cancel h)
  · intro e he
    have he' : e.val % g = x := (Finset.mem_filter.mp he).2
    have hq : e.val / g < r := (Nat.div_lt_iff_lt_mul hg).mpr (lt_of_lt_of_eq e.isLt hn)
    refine ⟨e.val / g, Finset.mem_range.mpr hq, Fin.ext ?_⟩
    change x + g * (e.val / g) = e.val
    rw [← he', Nat.mod_add_div]

private lemma department {k a r : ℕ} (hn : 2 * k + 1 = r * (2 * a + 1))
    (j : ℕ) (hj : j < a) :
    (PWDept k a j).card = 2 * r ∧ Disjoint (PWOutside k a) (PWDept k a j) := by
  constructor
  · have hdecomp : PWDept k a j =
        residue k (2 * a + 1) (2 * j) ∪ residue k (2 * a + 1) (2 * j + 1) := by
      ext e
      simp [PWDept, residue]
    have hd : Disjoint (residue k (2 * a + 1) (2 * j))
        (residue k (2 * a + 1) (2 * j + 1)) := by
      apply Finset.disjoint_left.mpr
      intro e he hf
      simp only [residue, Finset.mem_filter] at he hf
      omega
    rw [hdecomp, Finset.card_union_of_disjoint hd, residueCard hn (by omega),
      residueCard hn (by omega), Nat.two_mul]
  · apply Finset.disjoint_left.mpr
    intro e he hf
    simp only [PWOutside, PWDept, Finset.mem_filter] at he hf
    omega

-- The distances to a fixed requester have a common residue, including
-- those that wrap past zero, since each outside position ends a block.
private lemma distanceResidue {k a r : ℕ} (hn : 2 * k + 1 = r * (2 * a + 1))
    (i e : PWReader k) (he : e ∈ PWOutside k a) :
    PWDist e i % (2 * a + 1) = (i.val + 1) % (2 * a + 1) := by
  let g := 2 * a + 1
  have hmod : e.val % g = 2 * a := (Finset.mem_filter.mp he).2
  have hnext : e.val + 1 = g * (e.val / g + 1) := by
    have hd := Nat.mod_add_div e.val g
    rw [Nat.mul_succ]
    omega
  calc
    PWDist e i % g = (PWDist e i + (e.val + 1)) % g := by
      rw [hnext, Nat.add_mul_mod_self_left]
    _ = (i.val + 1) % g := by
      unfold PWDist
      split
      · rw [show i.val - e.val + (e.val + 1) = i.val + 1 by omega]
      · rw [show i.val + (2 * k + 1) - e.val + (e.val + 1) =
            i.val + 1 + r * (2 * a + 1) by omega]
        exact Nat.add_mul_mod_self_right _ _ _

-- For odd r, dividing by two bijects each parity class onto its own range.
private lemma parityCard {r b : ℕ} (hr : r % 2 = 1) (hb : b < 2) :
    ((Finset.range r).filter fun q => q % 2 = b).card = r / 2 + 1 - b := by
  refine Eq.trans ?_ (Finset.card_range (r / 2 + 1 - b))
  refine Finset.card_bij (fun q _ => q / 2) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
    omega
  · intro p hp q hq hpq
    simp only [Finset.mem_filter] at hp hq
    omega
  · intro t ht
    have := Finset.mem_range.mp ht
    refine ⟨2 * t + b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩ <;> omega

private lemma authCard {k a r : ℕ} (hr : r % 2 = 1) (hn : 2 * k + 1 = r * (2 * a + 1))
    (hout : (PWOutside k a).card = r) (i : PWReader k) :
    (PWAuth (PWOutside k a) i).card = r / 2 ∨
    (PWAuth (PWOutside k a) i).card = r / 2 + 1 := by
  let g := 2 * a + 1
  let S := PWOutside k a
  let x := (i.val + 1) % g
  let Q (e : PWReader k) := PWDist e i / g
  have hg : 0 < g := by omega
  have decomp (e : PWReader k) (he : e ∈ S) : x + g * Q e = PWDist e i := by
    have hd := Nat.mod_add_div (PWDist e i) g
    rw [show PWDist e i % g = x from distanceResidue hn i e he] at hd
    exact hd
  have inj : Set.InjOn Q ↑S := by
    intro e he f hf heq
    have h := decomp e he
    rw [heq, decomp f hf] at h
    apply Fin.ext
    unfold PWDist at h
    split_ifs at h <;> omega
  have full : S.image Q = Finset.range r := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hq
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hg).mpr
      change PWDist e i < r * (2 * a + 1)
      rw [← hn]
      unfold PWDist
      split <;> omega
    · rw [Finset.card_range, Finset.card_image_of_injOn inj]
      exact hout.ge
  let b := 1 - x % 2
  have hb : b < 2 := by omega
  have pred (e : PWReader k) (he : e ∈ S) : PWDist e i % 2 = 1 ↔ Q e % 2 = b := by
    have hd := decomp e he
    have hmul : g * Q e = 2 * (a * Q e) + Q e := by
      dsimp only [g]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    rw [hmul] at hd
    omega
  have hauth : PWAuth S i = S.filter fun e => Q e % 2 = b := by
    ext e
    simp only [PWAuth, Finset.mem_filter]
    exact and_congr_right (pred e)
  have count : (PWAuth S i).card = r / 2 + 1 - b := by
    rw [← parityCard hr hb, ← full, Finset.filter_image, ← hauth]
    symm
    apply Finset.card_image_of_injOn
    intro e he f hf h
    exact inj (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 h
  change (PWAuth S i).card = r / 2 ∨ (PWAuth S i).card = r / 2 + 1
  omega

/-- Index the readers in each class by their blocks. For outside readers
index their distances by blocks instead. A common residue and an odd block
length make authorization equivalent to a single parity of this index. -/
theorem S_outside_count_v1 : T_outside_count := by
  unfold T_outside_count
  intro k a r _hk _ha _hr hr hn
  have hout : (PWOutside k a).card = r := residueCard (x := 2 * a) hn (by omega)
  exact ⟨hout, department hn, authCard hr hn hout⟩

end ProtectiveWithdrawal.Cards
