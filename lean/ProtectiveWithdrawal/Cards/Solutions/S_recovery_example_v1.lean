module

public import ProtectiveWithdrawal.Cards.Theorems.T_recovery_example

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Reduce the finite parity and bound tests in the kernel. The constants
15 and 16 in the reflection add a full turn before natural subtraction. -/
theorem S_recovery_example_v1 : T_recovery_example := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [PWAuth, PWOutside, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  · rfl
  · rfl

end ProtectiveWithdrawal.Cards
