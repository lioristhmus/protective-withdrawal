module

public import ProtectiveWithdrawal.Cards.Theorems.T_tree_policy
public import ProtectiveWithdrawal.Cards.Theorems.T_charge_tree
public import ProtectiveWithdrawal.Cards.Theorems.T_offer_tools
public import ProtectiveWithdrawal.Cards.Theorems.T_width
public import ProtectiveWithdrawal.Cards.Theorems.T_discount_policy
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Multiset.Sort

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k a r : ℕ}

-- The bound on the sum keeps the collection finite independently of a.
private lemma finiteCover (K : ℕ) :
    ∃ U : Finset (List ℕ), ∀ qs : List ℕ,
      (∀ n ∈ qs, 1 ≤ n) → qs.sum ≤ K → qs ∈ U := by
  induction K with
  | zero =>
    refine ⟨{[]}, ?_⟩
    intro qs pos bound
    cases qs with
    | nil => exact Finset.mem_singleton_self _
    | cons n qs =>
      rw [List.sum_cons] at bound
      have := pos n (List.mem_cons_self ..)
      omega
  | succ K ih =>
    obtain ⟨U, hU⟩ := ih
    refine ⟨insert [] ((Finset.range (K + 2)).biUnion fun n => U.image (List.cons n)), ?_⟩
    intro qs pos bound
    cases qs with
    | nil => exact Finset.mem_insert_self ..
    | cons n qs =>
      rw [List.sum_cons] at bound
      have := pos n (List.mem_cons_self ..)
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨n, Finset.mem_range.mpr (by omega), Finset.mem_image_of_mem _ ?_⟩)
      exact hU qs (fun m hm => pos m (List.mem_cons_of_mem n hm)) (by omega)

private def profile (r : ℕ) (qs : List ℕ) : Prop :=
  qs.Pairwise (· ≥ ·) ∧ (∀ n ∈ qs, 1 ≤ n ∧ n ≤ 2 * r) ∧ qs.sum ≤ PWWidth r

private lemma profiles (r : ℕ) :
    ∃ U : Finset (List ℕ), ∀ qs, qs ∈ U ↔ profile r qs := by
  classical
  obtain ⟨U, hU⟩ := finiteCover (PWWidth r)
  refine ⟨U.filter (profile r), fun qs => Finset.mem_filter.trans ?_⟩
  exact ⟨And.right, fun h => ⟨hU qs (fun n hn => (h.2.1 n hn).1) h.2.2, h⟩⟩

private def counts (d : Fin a → ℕ) : Multiset ℕ :=
  (Finset.univ.filter (fun j => 0 < d j)).val.map d

-- Sorting preserves the sum, including when many departments pay the same cost.
private lemma hasProfile (d : Fin a → ℕ) (cap : ∀ j, d j ≤ 2 * r)
    (bound : (∑ j, d j) ≤ PWWidth r) :
    ∃ qs, profile r qs ∧ counts d = (qs : Multiset ℕ) := by
  refine ⟨(counts d).sort (· ≥ ·), ⟨Multiset.pairwise_sort _ _, ?_, ?_⟩,
    (Multiset.sort_eq _ _).symm⟩
  · intro n hn
    have hn' : n ∈ counts d := (Multiset.mem_sort _).mp hn
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hn'
    change j ∈ Finset.univ.filter (fun j => 0 < d j) at hj
    exact ⟨(Finset.mem_filter.mp hj).2, cap j⟩
  · rw [← Multiset.sum_coe, Multiset.sort_eq]
    change (∑ j : Fin a with 0 < d j, d j) ≤ PWWidth r
    rw [Finset.sum_filter_of_ne (fun _ _ h => Nat.pos_of_ne_zero h)]
    exact bound

variable {L : Type} [Fintype L]

private noncomputable def payoff (w : L → ℝ) (d : L → ℕ) (v : ℝ) : ℝ :=
  ∑ l, w l * (v - (d l : ℝ))

private lemma payoff_eq (w : L → ℝ) (d : L → ℕ) (v : ℝ) (hv : 0 < v) :
    payoff w d v = ((∑ l, w l) - ∑ l, w l * ((d l : ℝ) / v)) * v := by
  unfold payoff
  rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_sub, mul_assoc, div_mul_cancel₀ _ hv.ne']

private def treeSpec (d : L → Fin a → ℕ) (r : ℕ) (qs : List ℕ)
    (w : Finset L → L → ℝ) : Prop :=
  (∀ A, (∀ l, 0 ≤ w A l) ∧ (∀ l, 0 < w A l → l ∈ A) ∧
    (∑ l, w A l) ≤ 1 ∧
    (∀ l ∈ A, counts (d l) = (qs : Multiset ℕ) →
      (a : ℝ) ^ (-((PWWidth r : ℝ) / (4 * (r : ℝ)))) ≤ ∑ l, w A l)) ∧
  ∀ A B, B ⊆ A → ∀ j, (∀ l ∈ A, l ∉ B → 0 < d l j) →
    payoff (w B) (fun l => d l j) (4 * (r : ℝ)) ≤
      payoff (w A) (fun l => d l j) (4 * (r : ℝ))

-- At p = 1 the tree potential is exactly the payoff divided by v.
private lemma oneTree (tree : T_charge_tree) (ha : 2 ≤ a) (hr : 3 ≤ r)
    (d : L → Fin a → ℕ) (qs : List ℕ) (h : profile r qs) :
    ∃ w, treeSpec d r qs w := by
  have hv : 1 ≤ 4 * r := by omega
  have hv' : 0 < 4 * (r : ℝ) := by exact_mod_cast (show 0 < 4 * r from hv)
  have cap (n : ℕ) (hn : n ∈ qs) : 1 ≤ n ∧ n ≤ 4 * r :=
    ⟨(h.2.1 n hn).1, (h.2.1 n hn).2.trans (by omega)⟩
  have lim (n : ℕ) (hn : n ∈ qs) : (1 : ℝ) * n ≤ ((4 * r : ℕ) : ℝ) := by
    rw [one_mul]
    exact Nat.cast_le.mpr (cap n hn).2
  obtain ⟨w, mass, mono⟩ := tree L a (4 * r) (by omega) hv d qs 1 h.1 cap le_rfl lim
  have v_eq : ((4 * r : ℕ) : ℝ) = 4 * (r : ℝ) := by norm_cast
  refine ⟨w, ?_, ?_⟩
  · intro A
    obtain ⟨nn, supp, hi, lo⟩ := mass A
    refine ⟨nn, supp, hi, ?_⟩
    intro l hl he
    have lower := lo l hl he
    rw [v_eq] at lower
    refine le_trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ a by omega)) ?_) lower
    exact neg_le_neg (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.2.2) hv'.le)
  · intro A B sub j hj
    have hp := (mono A B sub).2 j hj
    simp only [Real.rpow_one, div_one, sub_self, Real.rpow_zero, one_mul, v_eq] at hp
    rw [payoff_eq _ _ _ hv', payoff_eq _ _ _ hv']
    exact mul_le_mul_of_nonneg_right hp hv'.le

variable {I : Type} [Fintype I]

private noncomputable def blend (M : ℝ) (w : I → L → ℝ) (l : L) : ℝ :=
  (∑ i, w i l) / M

private lemma blend_mass (M : ℝ) (w : I → L → ℝ) :
    (∑ l, blend M w l) = (∑ i, ∑ l, w i l) / M := by
  unfold blend
  rw [← Finset.sum_div, Finset.sum_comm]

private lemma blend_payoff (M : ℝ) (w : I → L → ℝ) (d : L → ℕ) (v : ℝ) :
    payoff (blend M w) d v = (∑ i, payoff (w i) d v) / M := by
  unfold payoff blend
  simp only [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]

omit [Fintype L] in
private lemma blend_supported (M : ℝ) (hM : 0 < M) (w : I → L → ℝ) {A : Finset L}
    (supp : ∀ i l, 0 < w i l → l ∈ A) (l : L) (hl : 0 < blend M w l) : l ∈ A := by
  by_contra hn
  apply (not_le_of_gt hl)
  exact div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun i _ =>
    le_of_not_gt fun h => hn (supp i l h)) hM.le

private lemma minimal_mem {S A : Finset (PWReader k)} :
    S ∈ PWLists a true A ↔ S ⊆ A ∧ PWMinimalList a S := by
  classical
  simp [PWLists]

private lemma minimal_allowed {S A : Finset (PWReader k)} (m : Bool)
    (h : S ∈ PWLists a true A) : S ∈ PWLists a m A := by
  classical
  cases m with
  | true => exact h
  | false =>
    obtain ⟨sub, hm⟩ := minimal_mem.mp h
    simpa [PWLists] using (show S ⊆ A ∧ PWOfferSuccess a S from ⟨sub, hm.1⟩)

-- Minimality is intrinsic to S. Losing it from the available family
-- therefore requires an omitted name in S.
private lemma loss {A B : Finset (PWReader k)} {j : Fin a} (hide : PWHides a A B j) :
    PWLists a true B ⊆ PWLists a true A ∧
      ∀ S ∈ PWLists a true A, S ∉ PWLists a true B → 0 < PWCharge a S j := by
  constructor
  · intro S hs
    obtain ⟨sub, hm⟩ := minimal_mem.mp hs
    exact minimal_mem.mpr ⟨sub.trans hide.1, hm⟩
  · intro S hs hn
    obtain ⟨sub, hm⟩ := minimal_mem.mp hs
    have ns : ¬ S ⊆ B := fun h => hn (minimal_mem.mpr ⟨h, hm⟩)
    obtain ⟨x, hx, hxB⟩ := Finset.not_subset.mp ns
    exact Finset.card_pos.mpr
      ⟨x, Finset.mem_inter.mpr ⟨hx, hide.2 (Finset.mem_sdiff.mpr ⟨sub hx, hxB⟩)⟩⟩

/-- Average the discounted weights of all count trees, including disabled
trees, and implement them by the discounted-mass criterion. A feasible
report has a minimal witness in one tree, which gives the uniform bound. -/
theorem S_tree_policy_v1 (tree : T_charge_tree) (offers : T_offer_tools)
    (width : T_width) (policy : T_discount_policy) : T_tree_policy := by
  classical
  intro r hr hodd
  obtain ⟨U, hU⟩ := profiles r
  let M := ∑ _i : ↥U, (1 : ℝ)
  have hM : 1 ≤ M := by
    have hi : [] ∈ U := (hU []).mpr (by simp [profile])
    exact Finset.single_le_sum (f := fun _ : ↥U => (1 : ℝ))
      (fun _ _ => zero_le_one) (Finset.mem_univ (⟨[], hi⟩ : ↥U))
  have pos : 0 < M := zero_lt_one.trans_le hM
  refine ⟨M, hM, ?_⟩
  intro k a hk ha size δ hδ hδ' H hH m
  obtain ⟨_, _, minimal, costs, _⟩ := offers k a r hk ha hr hodd size
  let d : Finset (PWReader k) → Fin a → ℕ := PWCharge a
  have build (i : ↥U) := oneTree tree ha hr d i.val ((hU i.val).mp i.property)
  let w (i : ↥U) := (build i).choose
  have hw (i : ↥U) : treeSpec d r i.val (w i) := (build i).choose_spec
  let W (A : Finset (PWReader k)) (i : ↥U) := w i (PWLists a true A)
  apply (policy k a r PWOfferMode.individual m δ H hk ha hr hodd size hδ hδ').mpr
  refine ⟨fun A => blend M (W A), ?_, ?_⟩
  · intro A legal success
    have law (i : ↥U) := (hw i).1 (PWLists a true A)
    have nn (i : ↥U) (S : Finset (PWReader k)) : 0 ≤ W A i S := (law i).1 S
    refine ⟨fun S => div_nonneg (Finset.sum_nonneg fun i _ => nn i S) pos.le, ?_, ?_, ?_⟩
    · intro S hs
      exact minimal_allowed m (blend_supported M pos (W A) (fun i => (law i).2.1) S hs)
    · obtain ⟨S, sub, hm⟩ := minimal A success
      obtain ⟨sum, cap, _⟩ := costs S (sub.trans legal.1)
      have bound := (width k a r hk ha hr hodd size S hm).1
      obtain ⟨qs, good, he⟩ := hasProfile (d S) cap (sum.le.trans bound)
      let i : ↥U := ⟨qs, (hU qs).mpr good⟩
      have lo := (law i).2.2.2 S (minimal_mem.mpr ⟨sub, hm⟩) he
      rw [blend_mass]
      refine hH.trans (div_le_div_of_nonneg_right (lo.trans ?_) pos.le)
      exact Finset.single_le_sum (f := fun t => ∑ T, W A t T)
        (fun t _ => Finset.sum_nonneg fun T _ => nn t T) (Finset.mem_univ i)
    · rw [blend_mass]
      exact (div_le_one pos).mpr (Finset.sum_le_sum fun i _ => (law i).2.2.1)
  · intro A B j _ _ hide _
    obtain ⟨sub, charge⟩ := loss hide
    change payoff (blend M (W B)) (fun S => d S j) (4 * (r : ℝ)) ≤
      payoff (blend M (W A)) (fun S => d S j) (4 * (r : ℝ))
    rw [blend_payoff, blend_payoff]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      (hw i).2 _ _ sub j charge) pos.le

end ProtectiveWithdrawal.Cards
