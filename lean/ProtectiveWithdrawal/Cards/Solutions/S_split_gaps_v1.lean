module

public import ProtectiveWithdrawal.Cards.Theorems.T_split_gaps
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k a r : ℕ}

private def joinPos (h : 2 * k + 1 = r * (2 * a + 1)) :
    Fin r × PWReader a ≃ PWReader k :=
  finProdFinEquiv.trans (finCongr h.symm)

private lemma joinVal (h : 2 * k + 1 = r * (2 * a + 1))
    (j : Fin r) (x : PWReader a) :
    (joinPos h (j, x)).val = x.val + (2 * a + 1) * j.val := rfl

private def sections (h : 2 * k + 1 = r * (2 * a + 1)) :
    Finset (PWReader k) ≃ (Fin r → Finset (PWReader a)) where
  toFun S j := Finset.univ.filter fun x => joinPos h (j, x) ∈ S
  invFun T := Finset.univ.filter fun y =>
    ((joinPos h).symm y).2 ∈ T ((joinPos h).symm y).1
  left_inv S := by
    apply Finset.ext
    intro y
    simp
  right_inv T := by
    funext j
    apply Finset.ext
    intro x
    simp

private lemma inSection (h : 2 * k + 1 = r * (2 * a + 1))
    (S : Finset (PWReader k)) (j : Fin r) (x : PWReader a) :
    x ∈ sections h S j ↔ joinPos h (j, x) ∈ S := by
  change x ∈ Finset.univ.filter (fun y => joinPos h (j, y) ∈ S) ↔ _
  simp

private lemma sizeSections (h : 2 * k + 1 = r * (2 * a + 1))
    (S : Finset (PWReader k)) : S.card = ∑ j, (sections h S j).card := by
  have hf : (Finset.univ.filter fun x => x ∈ S) = S := by ext; simp
  calc
    S.card = ∑ x : PWReader k, if x ∈ S then 1 else 0 := by
      rw [← Finset.card_filter, hf]
    _ = ∑ p : Fin r × PWReader a, if joinPos h p ∈ S then 1 else 0 :=
      ((joinPos h).sum_comp (fun x => if x ∈ S then (1 : ℕ) else 0)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      exact (Finset.card_filter (fun x => joinPos h (j, x) ∈ S) Finset.univ).symm

private lemma lastVal (a : ℕ) : (PWAt a (2 * a)).val = 2 * a :=
  Nat.mod_eq_of_lt (Nat.lt_succ_self _)

private lemma outsideSections (h : 2 * k + 1 = r * (2 * a + 1))
    (S : Finset (PWReader k)) :
    PWOutside k a ⊆ S ↔ ∀ j, PWAt a (2 * a) ∈ sections h S j := by
  have test (j : Fin r) (x : PWReader a) :
      joinPos h (j, x) ∈ PWOutside k a ↔ x.val = 2 * a := by
    simp only [PWOutside, Finset.mem_filter, Finset.mem_univ, true_and, joinVal,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
  constructor
  · intro hs j
    exact (inSection h S j _).mpr (hs ((test j _).mpr (lastVal a)))
  · intro hs y
    obtain ⟨⟨j, x⟩, rfl⟩ := (joinPos h).surjective y
    intro hy
    have hx : x = PWAt a (2 * a) := Fin.ext (((test j x).mp hy).trans (lastVal a).symm)
    rw [hx]
    exact (inSection h S j _).mp (hs j)

/-- Every position can serve as the successor of a lifted starting point. -/
private lemma predecessor (x : PWReader k) :
    ∃ t : ℕ, PWAt k (t + 1) = x := by
  refine ⟨2 * k + x.val, Fin.ext ?_⟩
  change (2 * k + x.val + 1) % (2 * k + 1) = x.val
  rw [show 2 * k + x.val + 1 = x.val + (2 * k + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

/-- Move by i steps from t. We know the position at t+1 and the label
one step after the desired position, so cancellation is valid even at zero. -/
private lemma slide {t i : ℕ} {x y : PWReader k}
    (ht : PWAt k (t + 1) = x) (he : x.val + i = y.val + 1) :
    PWAt k (t + i) = y := by
  have hx : t + 1 ≡ x.val [MOD 2 * k + 1] := by
    change (PWAt k (t + 1)).val = x.val % (2 * k + 1)
    rw [ht, Nat.mod_eq_of_lt x.isLt]
  have hy := hx.add_right i
  rw [he, show t + 1 + i = t + i + 1 by omega] at hy
  apply Fin.ext
  exact Eq.trans (Nat.ModEq.add_right_cancel' 1 hy) (Nat.mod_eq_of_lt y.isLt)

/-- If the successor is at residue zero, the start is an original name. -/
private lemma previousOutside (h : 2 * k + 1 = r * (2 * a + 1))
    {t : ℕ} {j : Fin r} {b : PWReader a}
    (ht : PWAt k (t + 1) = joinPos h (j, b)) (hb : b.val = 0) :
    PWAt k t ∈ PWOutside k a := by
  have hd : 2 * a + 1 ∣ 2 * k + 1 := ⟨r, h.trans (Nat.mul_comm _ _)⟩
  have hh : (t + 1) % (2 * a + 1) = 0 := by
    rw [← Nat.mod_mod_of_dvd _ hd]
    change (PWAt k (t + 1)).val % (2 * a + 1) = 0
    rw [ht, joinVal, Nat.add_mul_mod_self_left, hb, Nat.zero_mod]
  have hh' : t + 1 ≡ 2 * a + 1 [MOD 2 * a + 1] := hh.trans (Nat.mod_self _).symm
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change t % (2 * k + 1) % (2 * a + 1) = 2 * a
  rw [Nat.mod_mod_of_dvd _ hd]
  exact Eq.trans (Nat.ModEq.add_right_cancel' 1 hh') (Nat.mod_eq_of_lt (Nat.lt_succ_self _))

private lemma previousLast {u : ℕ} {b : PWReader a}
    (hu : PWAt a (u + 1) = b) (hb : b.val = 0) :
    PWAt a u = PWAt a (2 * a) := by
  have h : u + 1 ≡ 2 * a + 1 [MOD 2 * a + 1] := by
    change (PWAt a (u + 1)).val = (2 * a + 1) % (2 * a + 1)
    rw [hu, hb, Nat.mod_self]
  exact Fin.ext (Nat.ModEq.add_right_cancel' 1 h)

/-- Choose the block of the successor. From the start through the block's
last position, membership agrees on the two cycles, including a possible
start at the last position of the preceding block. -/
private lemma matching (h : 2 * k + 1 = r * (2 * a + 1))
    (S : Finset (PWReader k)) (hs : PWOutside k a ⊆ S)
    {t u : ℕ} {j : Fin r} {b : PWReader a}
    (ht : PWAt k (t + 1) = joinPos h (j, b)) (hu : PWAt a (u + 1) = b) :
    (∀ i ≤ 2 * a + 1 - b.val,
      PWAt k (t + i) ∈ S ↔ PWAt a (u + i) ∈ sections h S j) ∧
    PWAt a (u + (2 * a + 1 - b.val)) ∈ sections h S j := by
  have hl := (outsideSections h S).mp hs j
  constructor
  · intro i hi
    by_cases hz : b.val + i = 0
    · have hb : b.val = 0 := by omega
      have hi0 : i = 0 := by omega
      rw [hi0, Nat.add_zero, Nat.add_zero, previousLast hu hb]
      exact iff_of_true (hs (previousOutside h ht hb)) hl
    · let x : PWReader a := ⟨b.val + i - 1, by omega⟩
      have hx : x.val = b.val + i - 1 := rfl
      have hk : PWAt k (t + i) = joinPos h (j, x) :=
        slide ht (by rw [joinVal, joinVal, hx]; omega)
      have ha : PWAt a (u + i) = x := slide hu (by omega)
      rw [hk, ha, inSection]
  · have he : PWAt a (u + (2 * a + 1 - b.val)) = PWAt a (2 * a) :=
      slide hu (by rw [lastVal]; omega)
    rw [he]
    exact hl

/-- A successive gap cannot extend past a known selected position. -/
private lemma transfer {m n t u L d : ℕ}
    {S : Finset (PWReader m)} {T : Finset (PWReader n)}
    (hL : 0 < L) (hLen : L ≤ 2 * n + 1)
    (he : ∀ i ≤ L, PWAt m (t + i) ∈ S ↔ PWAt n (u + i) ∈ T)
    (hend : PWAt n (u + L) ∈ T) (ho : PWOddGaps T)
    (hd : 0 < d) (hs : PWAt m t ∈ S) (hf : PWAt m (t + d) ∈ S)
    (hgap : ∀ i : ℕ, 0 < i → i < d → PWAt m (t + i) ∉ S) : d % 2 = 1 := by
  have hle : d ≤ L := le_of_not_gt fun hlt =>
    hgap L hL hlt ((he L le_rfl).mpr hend)
  refine ho u d hd (hle.trans hLen) ((he 0 (Nat.zero_le _)).mp hs)
    ((he d hle).mp hf) ?_
  intro i hi hid hm
  exact hgap i hi hid ((he i (hid.le.trans hle)).mpr hm)

theorem S_split_gaps_v1 : T_split_gaps := by
  unfold T_split_gaps
  intro k a r _hk _ha hr _hrOdd h
  refine ⟨sections h, fun S => ⟨sizeSections h S, outsideSections h S, ?_⟩⟩
  intro hs
  constructor
  · intro ho j t d hd _hdMax hstart hfinish hgap
    let b := PWAt a (t + 1)
    obtain ⟨u, hu⟩ := predecessor (joinPos h (j, b))
    obtain ⟨he, hend⟩ := matching h S hs hu (rfl : PWAt a (t + 1) = b)
    have hg : 2 * a + 1 ≤ 2 * k + 1 := by
      rw [h]
      exact Nat.le_mul_of_pos_left _ (by omega)
    exact transfer (L := 2 * a + 1 - b.val) (by omega) (by omega)
      (fun i hi => (he i hi).symm) ((he _ le_rfl).mpr hend)
      ho hd hstart hfinish hgap
  · intro ho t d hd _hdMax hstart hfinish hgap
    obtain ⟨⟨j, b⟩, ht⟩ := (joinPos h).surjective (PWAt k (t + 1))
    obtain ⟨u, hu⟩ := predecessor b
    obtain ⟨he, hend⟩ := matching h S hs ht.symm hu
    exact transfer (L := 2 * a + 1 - b.val) (by omega) (by omega)
      he hend (ho j) hd hstart hfinish hgap

end ProtectiveWithdrawal.Cards
