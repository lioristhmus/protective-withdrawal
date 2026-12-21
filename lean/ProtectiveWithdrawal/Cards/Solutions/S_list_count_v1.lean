module

public import ProtectiveWithdrawal.Cards.Theorems.T_list_count
public import ProtectiveWithdrawal.Cards.Theorems.T_width
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- Each additional position either contributes one name or is left empty.
private lemma smallSets {α : Type} [DecidableEq α] (U : Finset α) (m : ℕ) :
    (U.powerset.filter fun S => S.card ≤ m).card ≤ (U.card + 1) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro S hS T hT
    have hs := (Finset.mem_filter.mp hS).2
    have ht := (Finset.mem_filter.mp hT).2
    exact (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)).trans
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)).symm
  | succ m ih =>
    let F := U.powerset.filter fun S => S.card ≤ m
    let P := U.product F
    let add : α × Finset α → Finset α := fun p => insert p.1 p.2
    have cover : (U.powerset.filter fun S => S.card ≤ m + 1) ⊆ P.image add ∪ F := by
      intro S hS
      obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hS
      by_cases hs0 : S = ∅
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, by simp [hs0]⟩)
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs0
      have sub := Finset.mem_powerset.mp hs
      have hm : S.erase x ∈ F := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub), ?_⟩
        rw [Finset.card_erase_of_mem hx]
        omega
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(x, S.erase x), Finset.mem_product.mpr ⟨sub hx, hm⟩, Finset.insert_erase hx⟩)
    calc
      _ ≤ (P.image add ∪ F).card := Finset.card_le_card cover
      _ ≤ (P.image add).card + F.card := Finset.card_union_le _ _
      _ ≤ P.card + F.card := Nat.add_le_add_right Finset.card_image_le _
      _ = (U.card + 1) * F.card := by
        rw [Nat.add_mul, Nat.one_mul]
        exact congrArg (· + F.card) (Finset.card_product U F)
      _ ≤ (U.card + 1) ^ (m + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ ih

private lemma countFamily {k a r m : ℕ} (ha : 2 ≤ a)
    (hn : 2 * k + 1 = r * (2 * a + 1)) (F : Finset (Finset (PWReader k)))
    (hF : ∀ S ∈ F, S.card ≤ m) :
    (F.card : ℝ) ≤ ((↑(r * 3 + 1 : ℕ) : ℝ) ^ m) * (a : ℝ) ^ m := by
  let U : Finset (PWReader k) := Finset.univ
  have hsub : F ⊆ U.powerset.filter fun S => S.card ≤ m :=
    fun S hs => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hF S hs⟩
  have hsize : U.card + 1 ≤ (r * 3 + 1) * a := by
    have hc : U.card = 2 * k + 1 := by rw [show U = Finset.univ from rfl,
      Finset.card_univ, Fintype.card_fin]
    rw [hc, hn, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left r (by omega)) (by omega)
  have h := ((Finset.card_le_card hsub).trans (smallSets U m)).trans
    (Nat.pow_le_pow_left hsize m)
  simpa only [Nat.cast_pow, Nat.cast_mul, mul_pow] using (Nat.cast_le (α := ℝ)).mpr h

private lemma listMem {k a : ℕ} {A S : Finset (PWReader k)} :
    S ∈ PWLists a true A ↔ S ⊆ A ∧ PWMinimalList a S := by
  classical
  simp [PWLists]

-- Exactly the lists containing the deleted name disappear. Erasing it
-- from each such list is injective and lowers the width by one.
private lemma deletion {k a r : ℕ} (ha : 2 ≤ a)
    (hn : 2 * k + 1 = r * (2 * a + 1)) (A : Finset (PWReader k)) (e : PWReader k)
    (hw : ∀ S ∈ PWLists a true A, S.card ≤ PWWidth r) :
    ((PWLists a true A).card : ℝ) - ((PWLists a true (A.erase e)).card : ℝ) ≤
      (↑(r * 3 + 1 : ℕ) : ℝ) ^ (PWWidth r - 1) * (a : ℝ) ^ (PWWidth r - 1) := by
  let D := PWLists a true A \ PWLists a true (A.erase e)
  have sub : PWLists a true (A.erase e) ⊆ PWLists a true A := by
    intro S hs
    obtain ⟨hS, hm⟩ := listMem.mp hs
    exact listMem.mpr ⟨hS.trans (Finset.erase_subset _ _), hm⟩
  have contains (S) (hs : S ∈ D) : e ∈ S := by
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨hS, hm⟩ := listMem.mp hin
    by_contra he
    exact hout (listMem.mpr ⟨Finset.subset_erase.mpr ⟨hS, he⟩, hm⟩)
  let f := fun S : Finset (PWReader k) => S.erase e
  have inj : Set.InjOn f D := by
    intro S hs T ht h
    exact Finset.erase_injOn' e (contains S hs) (contains T ht) h
  rw [← Nat.cast_sub (Finset.card_le_card sub), ← Finset.card_sdiff_of_subset sub,
    ← Finset.card_image_of_injOn inj]
  apply countFamily ha hn
  intro T ht
  obtain ⟨S, hs, rfl⟩ := Finset.mem_image.mp ht
  change (S.erase e).card ≤ _
  rw [Finset.card_erase_of_mem (contains S hs)]
  exact Nat.sub_le_sub_right (hw S (Finset.mem_sdiff.mp hs).1) 1

/-- Bound both families of sets by the number of words of the
appropriate length. Enlarge the common coefficient to absorb the
factor in the one-name estimate. -/
theorem S_list_count_v1 (width : T_width) : T_list_count := by
  unfold T_list_count
  intro r hr ho
  let W : ℝ := ↑(r * 3 + 1 : ℕ)
  let K := PWWidth r
  let C := max (2 : ℝ) (max (W ^ K) (W ^ (K - 1) * 2 ^ (4 * r)))
  have htotal : W ^ K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hloss : W ^ (K - 1) * 2 ^ (4 * r) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro k a hk ha hn M s A _hA
  have hw (S) (hs : S ∈ PWLists a true A) : S.card ≤ PWWidth r :=
    (width k a r hk ha hr ho hn S (listMem.mp hs).2).1
  have hapos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  constructor
  · exact (countFamily ha hn _ hw).trans (mul_le_mul_of_nonneg_right htotal
      (pow_nonneg hapos.le K))
  intro e _he
  have hK : K - 1 + 1 = K := by unfold K PWWidth; omega
  have hden : 0 < (2 : ℝ) ^ (4 * r) * a := mul_pos (pow_pos zero_lt_two _) hapos
  apply (deletion ha hn A e hw).trans
  apply (le_div_iff₀ hden).mpr
  calc
    _ = (W ^ (K - 1) * 2 ^ (4 * r)) * ((a : ℝ) ^ (K - 1) * a) :=
      mul_mul_mul_comm _ _ _ _
    _ = (W ^ (K - 1) * 2 ^ (4 * r)) * (a : ℝ) ^ K := by rw [← pow_succ, hK]
    _ ≤ M := mul_le_mul_of_nonneg_right hloss (pow_nonneg hapos.le K)

end ProtectiveWithdrawal.Cards
