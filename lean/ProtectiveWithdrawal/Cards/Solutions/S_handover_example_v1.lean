module

public import ProtectiveWithdrawal.Cards.Theorems.T_handover_example

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Give the three routing matrices explicitly and check each sum by kernel reduction. -/
theorem S_handover_example_v1 : T_handover_example := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨⟨by decide +kernel, fun _ _ => 0, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨by decide +kernel, fun i j => if i.val = 2 ∧ j.val = 0 then 1 else 0,
      by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨by decide +kernel, fun i j => if i.val = 0 ∧ j.val = 2 then 1 else 0,
      by decide +kernel⟩, by decide +kernel⟩
  · decide +kernel

end ProtectiveWithdrawal.Cards
