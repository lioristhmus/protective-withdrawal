module

public import ProtectiveWithdrawal.Cards.Theorems.T_uniform_trace
public import ProtectiveWithdrawal.Cards.Theorems.T_offer_tools
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k a H : ℕ}

-- Use the same two dates on every report.
private noncomputable def immediate (d x : ℝ) : ℝ := (x - d) / (1 - d)

private noncomputable def dates (H : ℕ) (p : ℝ) (t : Fin (H + 1)) : ℝ :=
  (if t = 0 then p else 0) + (if t = Fin.last H then 1 - p else 0)

private lemma dateTest (p : ℝ) (f : Fin (H + 1) → ℝ) :
    (∑ t, dates H p t * f t) = p * f 0 + (1 - p) * f (Fin.last H) := by
  simp [dates, add_mul, ite_mul, Finset.sum_add_distrib]

private lemma dateTotal (H : ℕ) (p : ℝ) : (∑ t, dates H p t) = 1 := by
  simpa using dateTest p (fun _ : Fin (H + 1) => (1 : ℝ))

private lemma dateNonneg {d x : ℝ} (hd : d < 1) (hx : d ≤ x ∧ x ≤ 1)
    (t : Fin (H + 1)) : 0 ≤ dates H (immediate d x) t := by
  have h := sub_pos.mpr hd
  have lo : 0 ≤ immediate d x := div_nonneg (sub_nonneg.mpr hx.1) h.le
  have hi : immediate d x ≤ 1 := (div_le_one₀ h).mpr (sub_le_sub_right hx.2 d)
  unfold dates
  apply add_nonneg
  · split
    · exact lo
    · exact le_rfl
  · split
    · exact sub_nonneg.mpr hi
    · exact le_rfl

private lemma dateDiscount {δ : ℝ} (hd : δ ^ H < 1) (x : ℝ) :
    (∑ t, dates H (immediate (δ ^ H) x) t * δ ^ t.val) = x := by
  rw [dateTest]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_last]
  have h : immediate (δ ^ H) x * (1 - δ ^ H) = x - δ ^ H :=
    div_mul_cancel₀ _ (sub_pos.mpr hd).ne'
  rw [mul_sub, mul_one] at h
  rw [sub_mul, one_mul, ← add_sub_assoc, add_comm, add_sub_assoc, h, add_comm, sub_add_cancel]

private noncomputable def dateEvent (p : ℝ) (E : Fin (H + 1) → Bool) : ℝ :=
  ∑ t, if E t then dates H p t else 0

private lemma dateEventEq (p : ℝ) (E : Fin (H + 1) → Bool) :
    dateEvent p E = (if E 0 then p else 0) + (if E (Fin.last H) then 1 - p else 0) := by
  simpa [dateEvent, mul_ite] using dateTest p (fun t => if E t then (1 : ℝ) else 0)

private lemma eventBound {d x y η : ℝ} (hd : d < 1) (hη : 0 ≤ η)
    (hxy : |x - y| ≤ η * (1 - d)) (E : Fin (H + 1) → Bool) :
    |dateEvent (immediate d x) E - dateEvent (immediate d y) E| ≤ η := by
  have h : |immediate d x - immediate d y| ≤ η := by
    rw [immediate, immediate, ← sub_div, sub_sub_sub_cancel_right, abs_div,
      abs_of_pos (sub_pos.mpr hd)]
    exact (div_le_iff₀ (sub_pos.mpr hd)).mpr hxy
  rw [dateEventEq, dateEventEq]
  cases E 0 <;> cases E (Fin.last H)
  · simpa using hη
  · simpa [sub_sub_sub_cancel_left, abs_sub_comm (immediate d y)] using h
  · simpa using h
  · simpa using hη

private noncomputable def joint (H : ℕ) (U : Finset (Finset (PWReader k)))
    (p : ℝ) : PWLaw k H :=
  fun S t => if S ∈ U then (U.card : ℝ)⁻¹ * dates H p t else 0

-- Restrict the list event before summing the date law. T need not be nonempty.
private lemma jointEvent {U T : Finset (Finset (PWReader k))} (p : ℝ)
    (P : Finset (PWReader k) → Prop) [DecidablePred P]
    (hT : ∀ S, S ∈ T ↔ S ∈ U ∧ P S)
    (E : Finset (PWReader k) → Fin (H + 1) → Bool) :
    (∑ S, ∑ t, if P S ∧ E S t then joint H U p S t else 0) =
      (U.card : ℝ)⁻¹ * ∑ S ∈ T, dateEvent p (E S) := by
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_subset (Finset.subset_univ T) ?_).symm ?_
  · intro S _ hn
    by_cases hu : S ∈ U
    · have hp : ¬ P S := fun hp => hn ((hT S).2 ⟨hu, hp⟩)
      simp [hp]
    · simp [joint, hu]
  · apply Finset.sum_congr rfl
    intro S hs
    obtain ⟨hu, hp⟩ := (hT S).1 hs
    simp [dateEvent, Finset.mul_sum, joint, hu, hp, mul_ite]

private lemma totalJoint (H : ℕ) (U : Finset (Finset (PWReader k))) (p : ℝ)
    (hu : U.Nonempty) : (∑ S, ∑ t, joint H U p S t) = 1 := by
  have h := jointEvent (U := U) (T := U) p (fun _ => True)
    (fun _ => by simp) (fun _ (_ : Fin (H + 1)) => true)
  have hpos : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr hu
  simpa [dateEvent, dateTotal, inv_mul_cancel₀ hpos.ne'] using h

private lemma fullEvent (U : Finset (Finset (PWReader k))) (p : ℝ)
    (E : Finset (PWReader k) → Fin (H + 1) → Bool) :
    (∑ S, ∑ t, if E S t then joint H U p S t else 0) =
      (U.card : ℝ)⁻¹ * ∑ S ∈ U, dateEvent p (E S) := by
  simpa using jointEvent (U := U) (T := U) p (fun _ => True) (fun _ => by simp) E

private lemma listMem {S A : Finset (PWReader k)} :
    S ∈ PWLists a true A ↔ S ⊆ A ∧ PWMinimalList a S := by
  simp [PWLists]

private lemma surviving {A : Finset (PWReader k)} {e : PWReader k} (S : Finset (PWReader k)) :
    S ∈ PWLists a true (A.erase e) ↔ S ∈ PWLists a true A ∧ e ∉ S := by
  rw [listMem, listMem, Finset.subset_erase, and_right_comm]

private lemma absenceMass (H : ℕ) (A : Finset (PWReader k)) (e : PWReader k) (p : ℝ) :
    PWAbsent (joint H (PWLists a true A) p) e =
      ((PWLists a true A).card : ℝ)⁻¹ * ((PWLists a true (A.erase e)).card : ℝ) := by
  simpa [PWAbsent, dateEvent, dateTotal] using
    jointEvent (U := PWLists a true A) (T := PWLists a true (A.erase e))
      p (fun S => e ∉ S) surviving (fun _ (_ : Fin (H + 1)) => true)

-- Both event probabilities use the same surviving lists. The factor
-- before each date probability after cross multiplication is 1 / |U|.
private lemma compareEvents (U T : Finset (Finset (PWReader k))) (ht : T.Nonempty)
    {d x y η : ℝ} (hd : d < 1) (hη : 0 ≤ η) (hxy : |x - y| ≤ η * (1 - d))
    (E : Finset (PWReader k) → Fin (H + 1) → Bool) :
    |(U.card : ℝ)⁻¹ * (∑ S ∈ T, dateEvent (immediate d x) (E S)) -
      ((U.card : ℝ)⁻¹ * (T.card : ℝ)) *
        ((T.card : ℝ)⁻¹ * ∑ S ∈ T, dateEvent (immediate d y) (E S))| ≤
      ((U.card : ℝ)⁻¹ * (T.card : ℝ)) * η := by
  have hp : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr ht
  have hn : 0 ≤ (U.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [mul_assoc _ (T.card : ℝ), ← mul_assoc (T.card : ℝ), mul_inv_cancel₀ hp.ne',
    one_mul, ← mul_sub, abs_mul, abs_of_nonneg hn, mul_assoc, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hn
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S ∈ T, η := Finset.sum_le_sum fun S _ => eventBound hd hη hxy (E S)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma erases {δ η : ℝ} {b : Bool} (hd : δ ^ H < 1) (hη : 0 ≤ η)
    (x : Finset (PWReader k) → ℝ)
    (osc : ∀ A, PWReport a (some b) A → PWOfferSuccess a A → ∀ e ∈ A,
      PWOfferSuccess a (A.erase e) → |x A - x (A.erase e)| ≤ η * (1 - δ ^ H))
    (mono : ∀ S T : Finset (PWReader k), S ⊆ T → PWOfferSuccess a S → PWOfferSuccess a T) :
    PWErases a (some b) η
      (fun A => joint H (PWLists a true A) (immediate (δ ^ H) (x A))) := by
  intro A legal success e he
  dsimp only
  rw [absenceMass]
  intro pos E
  have ht : (PWLists a true (A.erase e)).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero,
      mul_zero] at pos
    exact lt_irrefl _ pos
  obtain ⟨S, hs⟩ := ht
  obtain ⟨sub, hmin⟩ := listMem.mp hs
  have ok := mono _ _ sub hmin.1
  rw [jointEvent (T := PWLists a true (A.erase e)) _ (fun S => e ∉ S) surviving E,
    fullEvent]
  exact compareEvents _ _ ⟨S, hs⟩ hd hη (osc A legal success e he ok) E

private lemma utilityEq {δ : ℝ} (hd : δ ^ H < 1) (x : ℝ)
    (U : Finset (Finset (PWReader k))) (r : ℕ) (j : Fin a) :
    PWUtility a r δ (joint H U (immediate (δ ^ H) x)) j =
      x / U.card * ∑ S ∈ U, (4 * (r : ℝ) - (PWCharge a S j : ℝ)) := by
  rw [PWUtility, Finset.mul_sum]
  refine Eq.trans (Finset.sum_subset (Finset.subset_univ U) ?_).symm ?_
  · intro S _ hn
    simp [PWDiscounted, joint, hn]
  · apply Finset.sum_congr rfl
    intro S hs
    simp only [PWDiscounted, joint, hs, ite_true, mul_assoc, ← Finset.mul_sum,
      dateDiscount hd, div_eq_mul_inv]
    rw [mul_left_comm]

/-- Draw a minimal list uniformly and the date independently. On deleting
a name, conditioning on its absence exactly restricts the list lottery to
the surviving lists. Compare the two date lotteries separately on each
surviving list for the given public event. -/
theorem S_uniform_trace_v1 (offers : T_offer_tools) : T_uniform_trace := by
  intro k a r b δ η H hk ha hr hodd hsize hδ _ hη hd x
  dsimp only
  intro bounds compare osc
  obtain ⟨_, mono, minimal, charges, _⟩ := offers k a r hk ha hr hodd hsize
  let μ : PWMechanism k H := fun A => joint H (PWLists a true A) (immediate (δ ^ H) (x A))
  have empty (A : Finset (PWReader k)) (fail : ¬ PWOfferSuccess a A) :
      PWLists a true A = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro S hs
    obtain ⟨sub, hmin⟩ := listMem.mp hs
    exact fail (mono _ _ sub hmin.1)
  refine ⟨μ, ⟨?_, ?_⟩, erases hd hη x osc mono⟩
  · intro A legal
    constructor
    · intro success
      obtain ⟨S, sub, hmin⟩ := minimal A success
      have hu : (PWLists a true A).Nonempty := ⟨S, listMem.mpr ⟨sub, hmin⟩⟩
      refine ⟨?_, totalJoint H _ _ hu, ?_⟩
      · intro T t
        dsimp only [μ, joint]
        split
        · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (dateNonneg hd (bounds A legal success) t)
        · exact le_rfl
      · intro T t pos
        by_contra hn
        simp [μ, joint, hn] at pos
    · intro fail S t
      simp [μ, joint, empty A fail]
  · intro A B j legalA legalB hides
    dsimp only [μ]
    rw [utilityEq hd, utilityEq hd]
    by_cases hB : PWOfferSuccess a B
    · exact compare A B j legalA legalB hides hB
    · rw [empty B hB, Finset.sum_empty, mul_zero]
      by_cases hA : PWOfferSuccess a A
      · apply mul_nonneg
        · exact div_nonneg ((pow_nonneg hδ.le H).trans (bounds A legalA hA).1)
            (Nat.cast_nonneg _)
        · apply Finset.sum_nonneg
          intro S hs
          have cost := (charges S ((listMem.mp hs).1.trans legalA.1)).2.1 j
          apply sub_nonneg.mpr
          exact_mod_cast (show PWCharge a S j ≤ 4 * r by omega)
      · rw [empty A hA, Finset.sum_empty, mul_zero]

end ProtectiveWithdrawal.Cards
