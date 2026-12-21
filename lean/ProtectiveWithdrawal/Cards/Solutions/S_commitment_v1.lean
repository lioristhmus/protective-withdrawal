module

public import ProtectiveWithdrawal.Cards.Theorems.T_commitment
public import ProtectiveWithdrawal.Cards.Theorems.T_lottery
public import ProtectiveWithdrawal.Cards.Theorems.T_mixed_zero
public import ProtectiveWithdrawal.Cards.Theorems.T_unanimity

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- The uniform draw costs each department two in expectation. Use failure
within individual budgets to characterize equilibria without commitment. -/
theorem S_commitment_v1 (lottery : T_lottery) (zero : T_mixed_zero)
    (unanimity : T_unanimity) : T_commitment := by
  intro k a r hk ha hr hodd hn
  obtain ⟨threshold, draw⟩ := lottery k a r hk ha hr hodd hn
  refine ⟨threshold, ?_⟩
  intro har ε he hu
  let v : Fin a → ℝ := fun _ => 2 + ε
  let p : Fin a → ℝ := fun _ => 1 / (a : ℝ)
  obtain ⟨sign, fail⟩ := unanimity k a r hk ha hr hodd hn har ε he hu
  have hv (j) : 0 < v j := add_pos zero_lt_two he
  refine ⟨sign, ?_, zero k a v hv fail⟩
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp (j) : 0 < p j := div_pos zero_lt_one ha'
  have total : (∑ j, p j) = 1 := by
    change (∑ _ : Fin a, 1 / (a : ℝ)) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    exact div_mul_cancel₀ _ ha'.ne'
  have cost (j) : 2 * (r : ℝ) * p j < v j := by
    rw [← har, mul_assoc, mul_comm (a : ℝ), show p j * a = 1 from div_mul_cancel₀ _ ha'.ne',
      mul_one]
    exact lt_add_of_pos_right _ he
  obtain ⟨agreement, gain⟩ := draw v p hp total (fun j => (cost j).le)
  refine ⟨fun i j => if j = i then PWDept k a j.val else ∅, fun _ _ => rfl, agreement, ?_⟩
  intro j
  rw [gain]
  exact sub_pos.mpr (cost j)

end ProtectiveWithdrawal.Cards
