module

public import ProtectiveWithdrawal.Cards.Theorems.T_exact_trace
public import ProtectiveWithdrawal.Cards.Theorems.T_exact_score
public import ProtectiveWithdrawal.Cards.Theorems.T_offer_tools
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k a r H : ℕ}

private noncomputable def pointLaw (L : Finset (PWReader k)) (z : Fin (H + 1)) :
    PWLaw k H :=
  fun S t => if S = L then (if t = z then 1 else 0) else 0

private lemma pointOK {L A : Finset (PWReader k)} (z : Fin (H + 1))
    (ha : PWOfferSuccess a A) (hl : L ∈ PWLists a true A) :
    PWLawOK a true A (pointLaw L z) := by
  refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun h => (h ha).elim⟩
  · intro S t
    unfold pointLaw
    split_ifs <;> simp
  · rw [Finset.sum_eq_single_of_mem L (Finset.mem_univ L)]
    · simp [pointLaw]
    · intro S _ h
      simp [pointLaw, h]
  · intro S t hp
    by_cases h : S = L
    · exact h.symm ▸ hl
    · simp [pointLaw, h] at hp

private lemma pointValue (L : Finset (PWReader k)) (z : Fin (H + 1))
    (r : ℕ) (δ : ℝ) (j : Fin a) :
    PWUtility a r δ (pointLaw L z) j = δ ^ z.val * (4 * (r : ℝ) - PWCharge a L j) := by
  rw [PWUtility, Finset.sum_eq_single_of_mem L (Finset.mem_univ L)]
  · simp [PWDiscounted, pointLaw, ite_mul]
  · intro S _ h
    simp [PWDiscounted, pointLaw, h]

-- A strict score increase makes even a costless alternative unattractive.
private lemma laterPayoff {δ : ℝ} {d s t m n : ℕ}
    (hδ : 0 < δ) (h1 : δ < 1) (hd : δ ^ d ≤ 1 / 2)
    (hst : s < t) (hm : m ≤ 2 * r) :
    δ ^ (d * t) * (4 * (r : ℝ) - n) ≤ δ ^ (d * s) * (4 * (r : ℝ) - m) := by
  have he : d * s + d ≤ d * t := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left d (Nat.succ_le_of_lt hst)
  have hcost : (m : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hm
  have h4 : 0 ≤ 4 * (r : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg r)
  calc
    _ ≤ δ ^ (d * t) * (4 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg n)) (pow_nonneg hδ.le _)
    _ ≤ δ ^ (d * s + d) * (4 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ.le h1.le he) h4
    _ ≤ _ := by
      rw [pow_add, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ.le _)
      linarith only [hcost, mul_le_mul_of_nonneg_right hd h4]

-- Conditioning a point mass on a positive-probability omission leaves
-- every joint event unchanged.
private lemma pointOmission (L : Finset (PWReader k)) (z : Fin (H + 1))
    (e : PWReader k) (hu : 0 < PWAbsent (pointLaw L z) e) :
    e ∉ L ∧ PWAbsent (pointLaw L z) e = 1 ∧
    ∀ E : Finset (PWReader k) → Fin (H + 1) → Bool,
      (∑ S, ∑ t, if e ∉ S ∧ E S t then pointLaw L z S t else 0) =
      ∑ S, ∑ t, if E S t then pointLaw L z S t else 0 := by
  have u : PWAbsent (pointLaw L z) e = if e ∉ L then 1 else 0 := by
    rw [PWAbsent, Finset.sum_eq_single_of_mem L (Finset.mem_univ L)]
    · by_cases he : e ∈ L <;> simp [pointLaw, he]
    · intro S _ h
      simp [pointLaw, h]
  have he : e ∉ L := by
    intro h
    simp [u, h] at hu
  refine ⟨he, by simp [u, he], ?_⟩
  intro E
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases h : S = L
  · simp [h, he]
  · simp [pointLaw, h]

/-- Put unit mass on the chosen list and the scaled score on success,
and zero mass on failure. Surviving choices give identical joint laws. -/
theorem S_exact_trace_v1 (scores : T_exact_score) (tools : T_offer_tools) :
    T_exact_trace := by
  classical
  intro k a r hk ha hr ho hn δ η hδ h1 hη d hd b
  obtain ⟨L, t, spec⟩ := scores k a r hk ha hr ho hn
  obtain ⟨_, mono, _, charges, _⟩ := tools k a r hk ha hr ho hn
  let H := d * ((4 * r * a + 1) * 4 ^ r)
  let date (A : Finset (PWReader k)) (h : PWOfferSuccess a A) : Fin (H + 1) :=
    ⟨d * t A, Nat.lt_succ_of_le (Nat.mul_le_mul_left d (spec A h).2.1)⟩
  let μ : PWMechanism k H := fun A =>
    if h : PWOfferSuccess a A then pointLaw (L A) (date A h) else fun _ _ => 0
  have live (A) (h : PWOfferSuccess a A) : μ A = pointLaw (L A) (date A h) := by
    simp [μ, h]
  have dead (A) (h : ¬ PWOfferSuccess a A) : μ A = fun _ _ => 0 := by
    simp [μ, h]
  have chosen (A) (h : PWOfferSuccess a A) : L A ⊆ A ∧ PWMinimalList a (L A) := by
    simpa [PWLists] using (spec A h).1
  have value (A) (h : PWOfferSuccess a A) (j : Fin a) :
      PWUtility a r δ (μ A) j = δ ^ (d * t A) * (4 * (r : ℝ) - PWCharge a (L A) j) := by
    rw [live A h, pointValue]
  refine ⟨μ, ⟨?_, ?_⟩, ?_⟩
  · intro A _
    by_cases h : PWOfferSuccess a A
    · rw [live A h]
      exact pointOK _ h (spec A h).1
    · rw [dead A h]
      exact ⟨fun hs => (h hs).elim, fun _ _ _ => rfl⟩
  · intro A B j hA _ hide
    by_cases hs : PWOfferSuccess a A
    · have hc := (charges (L A) ((chosen A hs).1.trans hA.1)).2.1 j
      rw [value A hs]
      by_cases hb : PWOfferSuccess a B
      · rw [value B hb]
        rcases ((spec A hs).2.2 B hide.1 hb).2 with ⟨hl, ht⟩ | ht
        · rw [hl, ht]
        · exact laterPayoff hδ h1 hd ht hc
      · rw [dead B hb]
        simp only [PWUtility, PWDiscounted, zero_mul, Finset.sum_const_zero]
        apply mul_nonneg (pow_nonneg hδ.le _)
        have hc' : (PWCharge a (L A) j : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hc
        linarith only [hc', Nat.cast_nonneg (α := ℝ) r]
    · have hb : ¬ PWOfferSuccess a B := fun h => hs (mono B A hide.1 h)
      rw [dead A hs, dead B hb]
  · intro A _ hs e _
    dsimp only
    rw [live A hs]
    intro hu E
    obtain ⟨he, hu1, events⟩ := pointOmission (L A) (date A hs) e hu
    obtain ⟨hsub, hmin⟩ := chosen A hs
    have keep : L A ⊆ A.erase e := Finset.subset_erase.mpr ⟨hsub, he⟩
    have hb := mono _ _ keep hmin.1
    obtain ⟨hl, ht⟩ := ((spec A hs).2.2 _ (Finset.erase_subset e A) hb).1 keep
    have hz : date (A.erase e) hb = date A hs :=
      Fin.ext (congrArg (fun n => d * n) ht)
    rw [hu1, one_mul, one_mul, events E, live _ hb, hl, hz, sub_self, abs_zero]
    exact hη

end ProtectiveWithdrawal.Cards
