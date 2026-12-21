module

public import ProtectiveWithdrawal.Cards.Theorems.T_offer_tools
public import ProtectiveWithdrawal.Cards.Theorems.T_eligibility
public import ProtectiveWithdrawal.Cards.Theorems.T_minimal_pool
public import ProtectiveWithdrawal.Cards.Theorems.T_outside_count

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma minimalSublist {k a : ℕ} (A : Finset (PWReader k)) :
    PWOfferSuccess a A → ∃ S ⊆ A, PWMinimalList a S := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro ok
    by_cases h : ∃ e ∈ A, PWOfferSuccess a (A.erase e)
    · obtain ⟨e, he, ok'⟩ := h
      obtain ⟨S, hs, hm⟩ := ih _ (Finset.erase_ssubset he) ok'
      exact ⟨S, Finset.Subset.trans hs (Finset.erase_subset _ _), hm⟩
    · exact ⟨A, Finset.Subset.refl _, ok, fun e he he' => h ⟨e, he, he'⟩⟩

private lemma chargeSum {k a : ℕ} (S : Finset (PWReader k)) (hs : S ⊆ PWNames k a) :
    (∑ j, PWCharge a S j) = S.card := by
  let parts := fun j : Fin a => S ∩ PWDept k a j.val
  have cover : Finset.univ.biUnion parts = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hj).1
    · intro hx
      have bound : x.val % (2 * a + 1) < 2 * a + 1 := Nat.mod_lt _ (Nat.succ_pos _)
      have ne : x.val % (2 * a + 1) ≠ 2 * a :=
        fun he => Finset.mem_compl.mp (hs hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      let j : Fin a := ⟨x.val % (2 * a + 1) / 2, by omega⟩
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hx, ?_⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [j]
      omega
  calc
    (∑ j, PWCharge a S j) = (Finset.univ.biUnion parts).card := by
      symm
      apply Finset.card_biUnion
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro x hi hj
      have hi' := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      have hj' := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
      apply hij
      apply Fin.ext
      omega
    _ = S.card := congrArg Finset.card cover

/-- Use eligibility on the augmented pool, retain the same window witnesses
when enlarging it, and delete dispensable names by strict subset induction.
Partition the list by residue pairs. The diagonal pairs of Appendix A.2
realize success for individual whole departments. -/
theorem S_offer_tools_v1 (eligibility : T_eligibility) (minimum : T_minimal_pool)
    (outside : T_outside_count) : T_offer_tools := by
  intro k a r hk ha hr hodd hn
  have bridge (S : Finset (PWReader k)) : PWOfferSuccess a S ↔
      PWMinimum (2 * a + 1) Finset.univ (PWAuth (PWOutside k a ∪ S)) ↑(4 * k + 1 : ℕ) := by
    have allow : PWAllowable (PWAuth (PWOutside k a ∪ S)) :=
      fun _ _ he => (Finset.mem_filter.mp he).2
    exact (eligibility k (2 * a + 1) _ hk (by omega) allow).2.2.symm
  have classify (S : Finset (PWReader k)) :=
    (minimum k a r hk ha hr hodd hn).1 (PWOutside k a ∪ S)
      (fun _ hx => Finset.mem_union.mpr (Or.inl hx))
  have dept := (outside k a r hk ha hr hodd hn).2.1
  refine ⟨bridge, ?_, minimalSublist, ?_, ?_⟩
  · intro S T hst ok i t
    obtain ⟨d, hd, hm⟩ := ok i t
    obtain ⟨hu, hp⟩ := Finset.mem_filter.mp hm
    exact ⟨d, hd, Finset.mem_filter.mpr ⟨(Finset.mem_union.mp hu).elim
      (fun ho => Finset.mem_union.mpr (Or.inl ho))
      (fun hs => Finset.mem_union.mpr (Or.inr (hst hs))), hp⟩⟩
  · intro S hs
    refine ⟨chargeSum S hs, ?_, ?_⟩
    · intro j
      exact (Finset.card_le_card (show S ∩ PWDept k a j.val ⊆ PWDept k a j.val from
        fun _ hx => (Finset.mem_inter.mp hx).2)).trans_eq (dept j.val j.isLt).1
    · intro ok
      have lower := (classify S).1 ((bridge S).mp ok)
      apply lower.trans
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hu, ho⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp hu).resolve_left ho
  · intro j
    constructor
    · intro x hx
      exact Finset.mem_compl.mpr fun ho =>
        Finset.disjoint_left.mp (dept j.val j.isLt).2 ho hx
    · apply (bridge _).mpr
      apply And.left ((classify (PWDept k a j.val)).2.mpr ?_)
      refine ⟨j.val, j.val, le_rfl, j.isLt, ?_⟩
      ext x
      simp [PWOutside, PWDept, PWPair]

end ProtectiveWithdrawal.Cards
