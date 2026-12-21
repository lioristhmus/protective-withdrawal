module

public import ProtectiveWithdrawal.Cards.Theorems.T_volunteer
public import ProtectiveWithdrawal.Cards.Theorems.T_reg_cost
public import ProtectiveWithdrawal.Cards.Theorems.T_departments

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- A whole department suffices, while empty lists violate the cost
bound. Evaluate both possible deviations in each of the four profiles. -/
theorem S_volunteer_v1 (cost : T_reg_cost) (dept : T_departments) : T_volunteer := by
  intro v hv lists
  have reg := cost 7 2 3 (by decide) (by decide) (by decide) rfl rfl
  have legal (b : Fin 2 → Bool) : PWRegLegal (lists b) := by
    intro j
    cases h : b j <;> simp [lists, h]
  have success (b : Fin 2 → Bool) :
      PWRegSuccess (lists b) ↔ b 0 = true ∨ b 1 = true := by
    constructor
    · intro hs
      by_contra hn
      have no : ∀ j, b j ≠ true := Fin.forall_fin_two.mpr (not_or.mp hn)
      have low := ((reg.1 (lists b) (legal b)).2.2 hs).1
      simp [lists, no] at low
    · intro hb
      obtain ⟨i, hi⟩ : ∃ i, b i = true := hb.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
      apply (dept.2 7 2 3 (by decide) (by decide) (by decide) rfl rfl).1
        (PWRegPool (lists b)) (fun _ hx => Finset.mem_union.mpr (Or.inl hx))
      refine ⟨i.val, i.isLt, ?_⟩
      intro x hx
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩))
      simpa [lists, hi] using hx
  have size (j : Fin 2) : (PWDept 7 2 j.val).card = 6 := by
    simpa using (reg.2 j).2.2 j
  have pay (b : Fin 2 → Bool) (j : Fin 2) :
      PWRegPayoff v (lists b) j =
        (if b 0 = true ∨ b 1 = true then v j else 0) - (if b j then 6 else 0) := by
    simp only [PWRegPayoff, success]
    cases h : b j <;> simp [lists, h, size, mul_ite]
  intro b
  refine ⟨legal b, success b, ?_⟩
  simp only [Fin.forall_fin_two, Bool.forall_bool, pay]
  cases h₀ : b 0 <;> cases h₁ : b 1 <;>
    simp [Function.update, h₀, h₁, not_le.mpr (sub_pos.mpr (hv 0)),
      sub_nonneg.mpr (hv 0).le, sub_nonneg.mpr (hv 1).le]

end ProtectiveWithdrawal.Cards
