module

public import ProtectiveWithdrawal.Cards.Theorems.T_group_trace
public import ProtectiveWithdrawal.Cards.Theorems.T_drop
public import ProtectiveWithdrawal.Cards.Theorems.T_bands
public import ProtectiveWithdrawal.Cards.Theorems.T_shrink
public import ProtectiveWithdrawal.Cards.Theorems.T_disc_mass
import Mathlib.Tactic.Ring

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- At n+1 remaining names, reserve v(v+n)η for future errors.
-- One deletion multiplies the remainder of the bound by ρ.
private lemma reserveStep {x y v z η : ℝ} (hv : 1 ≤ v) (n : ℕ)
    (hx : x ≤ z + v * (v + ((n + 1 : ℕ) : ℝ)) * η)
    (hy : y ≤ (1 - 1 / v) * x + ((n : ℝ) + 1) * η) :
    y ≤ (1 - 1 / v) * z + v * (v + (n : ℝ)) * η := by
  have pos := zero_lt_one.trans_le hv
  have hρ : 0 ≤ 1 - 1 / v := sub_nonneg.mpr ((div_le_one₀ pos).mpr hv)
  have idv : (1 - 1 / v) * v = v - 1 := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ pos.ne']
  refine hy.trans ((add_le_add (mul_le_mul_of_nonneg_left hx hρ) (le_refl _)).trans_eq ?_)
  rw [Nat.cast_add_one, mul_add, ← mul_assoc (1 - 1 / v) (v * _),
    ← mul_assoc (1 - 1 / v) v, idv]
  ring

variable {k K m : ℕ}

private lemma reduceFirst {v η : ℝ} (hv : 1 ≤ v) (hm : 0 < m)
    (G : Fin K → Finset (PWReader k)) (i : Fin K)
    (disj : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (x : Finset (PWReader k) → ℝ)
    (step : ∀ A : Finset (PWReader k), A ⊆ Finset.univ.biUnion G →
      (∀ j, (A ∩ G j).Nonempty) → 2 ≤ (A ∩ G i).card →
      ∃ e ∈ A ∩ G i, x (A.erase e) ≤ (1 - 1 / v) * x A + (((A ∩ G i).card : ℝ) - 1) * η)
    (n : ℕ) (A : Finset (PWReader k)) (z : ℝ) (sub : A ⊆ Finset.univ.biUnion G)
    (first : (A ∩ G i).card = n + 1) (others : ∀ j, j ≠ i → (A ∩ G j).card = m)
    (upper : x A ≤ z + v * (v + (n : ℝ)) * η) :
    ∃ B : Finset (PWReader k), B ⊆ Finset.univ.biUnion G ∧ (∀ j, (B ∩ G j).Nonempty) ∧
      (B ∩ G i).card = 1 ∧ (∀ j, j ≠ i → (B ∩ G j).card = m) ∧
      x B ≤ (1 - 1 / v) ^ n * z + v ^ 2 * η := by
  have meet (j) : (A ∩ G j).Nonempty := by
    rw [← Finset.card_pos]
    by_cases h : j = i
    · rw [h, first]
      exact Nat.succ_pos _
    · rw [others j h]
      exact hm
  induction n generalizing A z with
  | zero =>
    refine ⟨A, sub, meet, first, others, ?_⟩
    simpa only [Nat.cast_zero, add_zero, pow_zero, one_mul, sq] using upper
  | succ n ih =>
    obtain ⟨e, he, hstep⟩ := step A sub meet (by omega)
    have same (j) (hne : j ≠ i) : A.erase e ∩ G j = A ∩ G j := by
      rw [Finset.erase_inter]
      exact Finset.erase_eq_of_notMem fun h =>
        Finset.disjoint_left.mp (disj i j hne.symm) (Finset.mem_inter.mp he).2
          (Finset.mem_inter.mp h).2
    have first' : (A.erase e ∩ G i).card = n + 1 := by
      rw [Finset.erase_inter, Finset.card_erase_of_mem he, first, Nat.add_one_sub_one]
    have others' (j) (hj : j ≠ i) : (A.erase e ∩ G j).card = m := by
      rw [same j hj, others j hj]
    have meet' (j) : (A.erase e ∩ G j).Nonempty := by
      by_cases h : j = i
      · rw [h, ← Finset.card_pos, first']
        exact Nat.succ_pos _
      · rw [same j h]
        exact meet j
    rw [first, Nat.cast_add_one, add_sub_cancel_right, Nat.cast_succ] at hstep
    rw [pow_succ, mul_assoc]
    exact ih _ _ ((Finset.erase_subset e A).trans sub) first' others'
      (reserveStep hv n upper hstep) meet'

private lemma remainingProduct {B : Finset (PWReader k)} {G : Fin K → Finset (PWReader k)}
    {i : Fin K} (first : (B ∩ G i).card = 1)
    (others : ∀ j, j ≠ i → (B ∩ G j).card = m) :
    (∏ j, (2 : ℝ) / (((B ∩ G j).card : ℝ) + 1)) = (2 / ((m : ℝ) + 1)) ^ (K - 1) := by
  have rest : (∏ j ∈ Finset.univ.erase i, (2 : ℝ) / (((B ∩ G j).card : ℝ) + 1)) =
      ∏ _j ∈ Finset.univ.erase i, (2 : ℝ) / ((m : ℝ) + 1) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [others j (Finset.mem_erase.mp hj).1]
  rw [← Finset.mul_prod_erase _ (fun j => (2 : ℝ) / (((B ∩ G j).card : ℝ) + 1))
      (Finset.mem_univ i), first, Nat.cast_one, one_add_one_eq_two, div_self two_ne_zero,
    one_mul, rest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- Use the trace condition while reducing one group to a singleton.
Truthfulness then supplies the product estimate for the remaining groups. -/
theorem S_group_trace_v1 (drop : T_drop) (bands : T_bands) (shrink : T_shrink)
    (mass : T_disc_mass) : T_group_trace := by
  intro k a r hk ha hr odd size wide δ η hδ hδ' hη b H possible
  obtain ⟨μ, mech, erase⟩ := possible
  let v := 4 * r
  let m := a / PWWidth r
  have hv : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ 4 * r by omega)
  have hK : 0 < PWWidth r := by unfold PWWidth; omega
  have hm : 0 < m := Nat.div_pos wide hK
  have total : (∑ _ : Fin (PWWidth r), m) ≤ a := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
    exact Nat.div_mul_le_self a _
  obtain ⟨G, card, disj, single, test⟩ :=
    bands k a r hk ha hr odd size (fun _ => m) (fun _ => hm) total
  let U := Finset.univ.biUnion G
  let i : Fin (PWWidth r) := ⟨0, hK⟩
  let x (A : Finset (PWReader k)) := ∑ S, PWDiscounted δ (μ A) S
  have count (j) : (U ∩ G j).card = m := by
    have sub : G j ⊆ U := fun _ he => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he⟩
    rw [Finset.inter_eq_right.mpr sub, card]
  have success : PWOfferSuccess a U := by
    apply (test U (Finset.Subset.refl _)).mpr
    intro j
    rw [← Finset.card_pos, count]
    exact hm
  have legal (A : Finset (PWReader k)) (sub : A ⊆ U) : PWReport a (some b) A := by
    refine ⟨sub.trans single.1, ?_⟩
    cases b
    · trivial
    · intro j
      exact (Finset.card_le_card (Finset.inter_subset_inter_right sub)).trans (single.2 j)
  have hu : x U ≤ 1 := ((mass k a H true δ hδ hδ' U success).1 _
    (mech.1 U (legal U (Finset.Subset.refl _)))).2.2.2
  have upper : x U ≤ 1 + (v : ℝ) * ((v : ℝ) + ((m - 1 : ℕ) : ℝ)) * η :=
    hu.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hη))
  have step (A : Finset (PWReader k)) (sub : A ⊆ U) (meet : ∀ j, (A ∩ G j).Nonempty)
      (hs : 2 ≤ (A ∩ G i).card) :
      ∃ e ∈ A ∩ G i, x (A.erase e) ≤ (1 - 1 / (v : ℝ)) * x A + (((A ∩ G i).card : ℝ) - 1) * η := by
    obtain ⟨e, he, hx, _⟩ := drop k a r hk ha hr odd size δ η hδ hδ' hη b H μ mech erase G
      disj single test A sub ((test A sub).mpr meet) i hs
    refine ⟨e, he, ?_⟩
    rw [show (v : ℝ) = 4 * (r : ℝ) by unfold v; rw [Nat.cast_mul, Nat.cast_ofNat]]
    exact hx
  obtain ⟨B, sub, meet, first, others, bound⟩ :=
    reduceFirst hv hm G i disj x step (m - 1) U 1 (Finset.Subset.refl _)
      (by rw [count, Nat.sub_add_cancel hm]) (fun j _ => count j) upper
  have good := (test B sub).mpr meet
  have lo : δ ^ H ≤ x B := ((mass k a H true δ hδ hδ' B good).1 _
    (mech.1 B (legal B sub))).2.2.1
  have prod := shrink k a r hk ha hr odd size δ hδ hδ' b true H μ mech G disj single test
    B sub good
  rw [remainingProduct first others] at prod
  rw [mul_one] at bound
  exact prod.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ((pow_nonneg hδ.le H).trans lo) bound v)
    (pow_nonneg (div_nonneg zero_le_two (add_nonneg (Nat.cast_nonneg _) zero_le_one)) _))

end ProtectiveWithdrawal.Cards
