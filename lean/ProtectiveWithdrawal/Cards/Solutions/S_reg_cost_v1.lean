module

public import ProtectiveWithdrawal.Cards.Theorems.T_reg_cost
public import ProtectiveWithdrawal.Cards.Theorems.T_minimal_pool
public import ProtectiveWithdrawal.Cards.Theorems.T_outside_count
public import ProtectiveWithdrawal.Cards.Theorems.T_departments

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma sameDepartment {k a : ℕ} {i j : Fin a} {x : PWReader k}
    (hi : x ∈ PWDept k a i.val) (hj : x ∈ PWDept k a j.val) : i = j := by
  have hu := (Finset.mem_filter.mp hi).2
  have hv := (Finset.mem_filter.mp hj).2
  apply Fin.ext
  omega

private lemma registeredMem {k a : ℕ} {S : PWRegistration k a} {j : Fin a}
    {x : PWReader k} (hx : x ∈ S j) : x ∈ PWRegPool S :=
  Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩))

private lemma outsideSubset {k a : ℕ} (S : PWRegistration k a) :
    PWOutside k a ⊆ PWRegPool S :=
  fun _ hx => Finset.mem_union.mpr (Or.inl hx)

/-- Count the disjoint union of the registered lists and recover each
list from the pool. Apply the classification in A.2 to this pool, and
the whole-department criterion in A.1 to the single-provider profiles. -/
theorem S_reg_cost_v1 (minimum : T_minimal_pool) (outside : T_outside_count)
    (departments : T_departments) : T_reg_cost := by
  intro k a r hk ha hr hodd hn
  have dept := (outside k a r hk ha hr hodd hn).2.1
  have excl (j : Fin a) {x : PWReader k} (hx : x ∈ PWDept k a j.val) :
      x ∉ PWOutside k a :=
    fun ho => Finset.disjoint_left.mp (dept j.val j.isLt).2 ho hx
  constructor
  · intro S legal
    have diff : PWRegPool S \ PWOutside k a = Finset.univ.biUnion S := by
      ext x
      constructor
      · intro hx
        obtain ⟨hp, hno⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp hp).resolve_left hno
      · intro hx
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_sdiff.mpr ⟨registeredMem hj, excl j (legal j hj)⟩
    have cost : (PWRegPool S \ PWOutside k a).card = ∑ j, (S j).card := by
      rw [diff]
      apply Finset.card_biUnion
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun _ hi hj =>
        hij (sameDepartment (legal i hi) (legal j hj))
    have recover (j : Fin a) : PWRegPool S ∩ PWDept k a j.val = S j := by
      ext x
      constructor
      · intro hx
        obtain ⟨hp, hd⟩ := Finset.mem_inter.mp hx
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp
          ((Finset.mem_union.mp hp).resolve_left (excl j hd))
        have he : i = j := sameDepartment (legal i hi) hd
        exact he ▸ hi
      · intro hx
        exact Finset.mem_inter.mpr ⟨registeredMem hx, legal j hx⟩
    refine ⟨cost, recover, ?_⟩
    intro success
    have classify := minimum k a r hk ha hr hodd hn
    obtain ⟨lower, pairs⟩ := classify.1 (PWRegPool S) (outsideSubset S)
    refine ⟨(lower success).trans_eq cost, ?_⟩
    intro heq
    obtain ⟨u, v, huv, hva, hp⟩ := pairs.mp ⟨success, cost.trans heq⟩
    refine ⟨⟨u, lt_of_le_of_lt huv hva⟩, ⟨v, hva⟩, huv, ?_⟩
    intro j
    rw [← recover j, hp]
    simp only [Fin.ext_iff]
    exact classify.2.2 u v huv hva j.val j.isLt
  · intro i S
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases h : j = i <;> simp [S, h]
    · apply (departments.2 k a r hk ha hr hodd hn).1 (PWRegPool S) (outsideSubset S)
      refine ⟨i.val, i.isLt, ?_⟩
      intro x hx
      apply registeredMem (j := i)
      simpa [S] using hx
    · intro j
      by_cases h : j = i
      · subst j
        simpa [S] using (dept i.val i.isLt).1
      · simp [S, h]

end ProtectiveWithdrawal.Cards
