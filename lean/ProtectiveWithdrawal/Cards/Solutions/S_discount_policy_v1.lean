module

public import ProtectiveWithdrawal.Cards.Theorems.T_discount_policy
public import ProtectiveWithdrawal.Cards.Theorems.T_disc_mass
public import ProtectiveWithdrawal.Cards.Theorems.T_offer_tools
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma noAgreementUtility {k a r H : ℕ} {δ : ℝ} {m : Bool}
    {A : Finset (PWReader k)} {p : PWLaw k H} (hp : PWLawOK a m A p)
    (hA : ¬ PWOfferSuccess a A) (j : Fin a) : PWUtility a r δ p j = 0 := by
  simp [PWUtility, PWDiscounted, hp.2 hA]

/-- Implement feasible reports separately and assign zero mass on failure.
A legal omission that destroys feasibility gives zero payoff, while on
success each supported list charges at most 2r to the reporting department. -/
theorem S_discount_policy_v1 (mass : T_disc_mass) (offers : T_offer_tools) :
    T_discount_policy := by
  classical
  intro k a r mode m δ H hk ha hr hodd hsize hδ hδ'
  have implement := mass k a H m δ hδ hδ'
  constructor
  · rintro ⟨μ, law, truthful⟩
    refine ⟨fun A => PWDiscounted δ (μ A), ?_, ?_⟩
    · intro A legal success
      exact (implement A success).1 (μ A) (law A legal)
    · intro A B j legalA legalB hides _
      exact truthful A B j legalA legalB hides
  · rintro ⟨q, valid, comparison⟩
    have realize : ∀ A : Finset (PWReader k), ∃ p : PWLaw k H,
        PWReport a mode A → PWLawOK a m A p ∧
          (PWOfferSuccess a A → PWDiscounted δ p = q A) := by
      intro A
      by_cases legal : PWReport a mode A
      · by_cases success : PWOfferSuccess a A
        · obtain ⟨pos, lists, lo, hi⟩ := valid A legal success
          obtain ⟨p, hp, eq⟩ := (implement A success).2 (q A) pos lists lo hi
          exact ⟨p, fun _ => ⟨hp, fun _ => eq⟩⟩
        · exact ⟨fun _ _ => 0, fun _ =>
            ⟨⟨fun h => (success h).elim, fun _ _ _ => rfl⟩, fun h => (success h).elim⟩⟩
      · exact ⟨fun _ _ => 0, fun h => (legal h).elim⟩
    let μ : PWMechanism k H := fun A => (realize A).choose
    have spec (A : Finset (PWReader k)) (legal : PWReport a mode A) :
        PWLawOK a m A (μ A) ∧ (PWOfferSuccess a A → PWDiscounted δ (μ A) = q A) :=
      (realize A).choose_spec legal
    obtain ⟨_, mono, _, charges, _⟩ := offers k a r hk ha hr hodd hsize
    refine ⟨μ, fun A legal => (spec A legal).1, ?_⟩
    intro A B j legalA legalB hides
    by_cases successB : PWOfferSuccess a B
    · have successA := mono B A hides.1 successB
      unfold PWUtility
      rw [(spec B legalB).2 successB, (spec A legalA).2 successA]
      exact comparison A B j legalA legalB hides successB
    · rw [noAgreementUtility (spec B legalB).1 successB]
      by_cases successA : PWOfferSuccess a A
      · obtain ⟨pos, lists, _, _⟩ := valid A legalA successA
        rw [PWUtility, (spec A legalA).2 successA]
        apply Finset.sum_nonneg
        intro S _
        rcases (pos S).eq_or_lt with hz | hp
        · exact le_of_eq (by rw [← hz, zero_mul])
        · have sub : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp (lists S hp)).1
          have cost := (charges S (sub.trans legalA.1)).2.1 j
          apply mul_nonneg hp.le
          apply sub_nonneg.mpr
          exact_mod_cast (show PWCharge a S j ≤ 4 * r by omega)
      · exact le_of_eq (noAgreementUtility (spec A legalA).1 successA j).symm

end ProtectiveWithdrawal.Cards
