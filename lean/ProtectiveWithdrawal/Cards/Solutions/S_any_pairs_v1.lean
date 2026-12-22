module

public import ProtectiveWithdrawal.Cards.Theorems.T_any_pairs
public import ProtectiveWithdrawal.Cards.Theorems.T_affordable
public import ProtectiveWithdrawal.Cards.Theorems.T_outside_count
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- A jump by a fixed number of positions is injective even at the cut. -/
private lemma jumpInj (k j : ℕ) :
    Function.Injective (fun x : PWReader k => PWAt k (x.val + j)) := by
  intro x y e
  have h : x.val + j ≡ y.val + j [MOD 2 * k + 1] := congrArg Fin.val e
  have h' : x.val % (2 * k + 1) = y.val % (2 * k + 1) :=
    Nat.ModEq.add_right_cancel' j h
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h'
  exact Fin.ext h'

/-- A long gap ends at the next outside name. From an outside name the
distance is one block, and from a second addition it is two less. -/
private lemma longGap {a t d : ℕ} (ha : 2 ≤ a) (hd : 0 < d)
    (start : t % (2 * a + 1) = 2 * a ∨ t % (2 * a + 1) = 1)
    (finish : (t + d) % (2 * a + 1) = 2 * a)
    (skip : ∀ j : ℕ, 0 < j → j < d → (t + j) % (2 * a + 1) ≠ 2 * a) :
    d % 2 = 1 := by
  rcases start with hs | hs
  · have upper : d ≤ 2 * a + 1 := by
      apply le_of_not_gt
      intro h
      apply skip (2 * a + 1) (Nat.succ_pos _) h
      rwa [Nat.add_mod_right]
    have eq : t + d ≡ t + 0 [MOD 2 * a + 1] := finish.trans hs.symm
    have eq' : d % (2 * a + 1) = 0 % (2 * a + 1) := Nat.ModEq.add_left_cancel' t eq
    by_cases hlt : d < 2 * a + 1
    · rw [Nat.mod_eq_of_lt hlt, Nat.zero_mod] at eq'
      omega
    · omega
  · have upper : d ≤ 2 * a - 1 := by
      apply le_of_not_gt
      intro h
      apply skip (2 * a - 1) (by omega) h
      rw [← Nat.mod_add_mod t, hs, Nat.mod_eq_of_lt (show 1 + (2 * a - 1) < 2 * a + 1 by omega)]
      omega
    rw [← Nat.mod_add_mod t, hs, Nat.mod_eq_of_lt (show 1 + d < 2 * a + 1 by omega)] at finish
    omega

/-- One-step and two-step images have residues zero and one. Each
insertion has its predecessor in the pool, and each first insertion has
its successor there too. This forces every gap to be odd. -/
private lemma pairedPool {k a : ℕ} (ha : 2 ≤ a) (dvd : 2 * a + 1 ∣ 2 * k + 1)
    (X : Finset (PWReader k)) (hX : X ⊆ PWOutside k a) :
    let added := (X.image fun x => PWAt k (x.val + 1)) ∪
      (X.image fun x => PWAt k (x.val + 2))
    let S := PWOutside k a ∪ added
    S \ PWOutside k a = added ∧ added.card = X.card + X.card ∧ PWOddGaps S := by
  intro added S
  let f := fun x : PWReader k => PWAt k (x.val + 1)
  let h := fun x : PWReader k => PWAt k (x.val + 2)
  have step (u : ℕ) : f (PWAt k u) = PWAt k (u + 1) :=
    Fin.ext (Nat.mod_add_mod _ _ _)
  have twice (x : PWReader k) : f (f x) = h x := step (x.val + 1)
  have outside (u : ℕ) : PWAt k u ∈ PWOutside k a ↔ u % (2 * a + 1) = 2 * a := by
    simp only [PWOutside, Finset.mem_filter, Finset.mem_univ, true_and, PWAt,
      Nat.mod_mod_of_dvd _ dvd]
  have first (y : PWReader k) (hy : y ∈ X.image f) : y.val % (2 * a + 1) = 0 := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    change (x.val + 1) % (2 * k + 1) % (2 * a + 1) = 0
    rw [Nat.mod_mod_of_dvd _ dvd, ← Nat.mod_add_mod x.val,
      (Finset.mem_filter.mp (hX hx)).2, Nat.mod_self]
  have second (y : PWReader k) (hy : y ∈ X.image h) : y.val % (2 * a + 1) = 1 := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [← twice]
    change ((f x).val + 1) % (2 * k + 1) % (2 * a + 1) = 1
    rw [Nat.mod_mod_of_dvd _ dvd, ← Nat.mod_add_mod (f x).val,
      first _ (Finset.mem_image_of_mem f hx), Nat.mod_eq_of_lt (show 0 + 1 < 2 * a + 1 by omega)]
  have disj : Disjoint (X.image f) (X.image h) := by
    apply Finset.disjoint_left.mpr
    intro x h1 h2
    have := first x h1
    have := second x h2
    omega
  have fresh : Disjoint added (PWOutside k a) := by
    apply Finset.disjoint_left.mpr
    intro x hx ho
    have := (Finset.mem_filter.mp ho).2
    rcases Finset.mem_union.mp hx with hf | hh
    · have := first x hf
      omega
    · have := second x hh
      omega
  refine ⟨(Finset.union_sdiff_left _ _).trans (Finset.sdiff_eq_self_of_disjoint fresh),
    (Finset.card_union_of_disjoint disj).trans (congrArg₂ Nat.add
      (Finset.card_image_of_injective X (jumpInj k 1))
      (Finset.card_image_of_injective X (jumpInj k 2))), ?_⟩
  have keep : PWOutside k a ⊆ S := Finset.subset_union_left
  have left (x) (hx : x ∈ X) : f x ∈ S :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f hx))
  have right (x) (hx : x ∈ X) : h x ∈ S :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem h hx))
  intro t d hd _ ht he skip
  by_cases hshort : d = 1
  · omega
  have start : t % (2 * a + 1) = 2 * a ∨ t % (2 * a + 1) = 1 := by
    rcases Finset.mem_union.mp ht with ho | hi
    · exact Or.inl ((outside t).mp ho)
    rcases Finset.mem_union.mp hi with hf | hh
    · obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp hf
      exfalso
      apply skip 1 (by omega) (by omega)
      rw [← step, ← eq, twice]
      exact right x hx
    · right
      have hy := second _ hh
      change t % (2 * k + 1) % (2 * a + 1) = 1 at hy
      rwa [Nat.mod_mod_of_dvd _ dvd] at hy
  have finish : (t + d) % (2 * a + 1) = 2 * a := by
    rcases Finset.mem_union.mp he with ho | hi
    · exact (outside _).mp ho
    have pred : ∃ z ∈ S, f z = PWAt k (t + d) := by
      rcases Finset.mem_union.mp hi with hf | hh
      · obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp hf
        exact ⟨x, keep (hX hx), eq⟩
      · obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp hh
        exact ⟨f x, left x hx, (twice x).trans eq⟩
    obtain ⟨z, hz, eq⟩ := pred
    have ep : f (PWAt k (t + (d - 1))) = f z := by
      rw [step, eq, show t + (d - 1) + 1 = t + d by omega]
    exfalso
    apply skip (d - 1) (by omega) (by omega)
    rwa [show PWAt k (t + (d - 1)) = z from jumpInj k 1 ep]
  exact longGap ha hd start finish fun j hj hlt eq => skip j hj hlt (keep ((outside _).mpr eq))

/-- Apply the minimum-size criterion to the explicit construction for
each choice of outside names. The outside count ensures choices exist. -/
theorem S_any_pairs_v1 (afford : T_affordable) (count : T_outside_count) : T_any_pairs := by
  unfold T_any_pairs
  intro k a r hk ha hr hodd hn O good
  have size : O.card = r := (count k a r hk ha hr hodd hn).1
  refine ⟨Finset.exists_subset_card_eq (by omega : (r + 1) / 2 ≤ O.card), ?_⟩
  intro X hX hx added S
  have dvd : 2 * a + 1 ∣ 2 * k + 1 := ⟨r, hn.trans (Nat.mul_comm _ _)⟩
  obtain ⟨fresh, pairs, odd⟩ := pairedPool ha dvd X hX
  have addsize : added.card = r + 1 := pairs.trans (by omega)
  have diff : (S \ O).card = r + 1 := (congrArg Finset.card fresh).trans addsize
  have keep : O ⊆ S := Finset.subset_union_left
  have total := Finset.card_sdiff_add_card_eq_card keep
  have rule := (afford k a r hk ha hr hodd hn).1
  refine ⟨fresh, addsize, by omega, odd, ((rule S keep).2 diff).mpr odd, ?_⟩
  intro U hu hg
  rw [addsize]
  exact (rule U hu).1 hg

end ProtectiveWithdrawal.Cards
