module

public import ProtectiveWithdrawal.Cards.Definitions.D_registration_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- In the fifteen-reader game of §4.1 each department either registers
all its members or registers nobody. Success requires at least one volunteer
and is guaranteed by one. If both values exceed six, pure equilibria under
these binary deviations are exactly the profiles with one volunteer. -/
def T_volunteer : Prop :=
  ∀ v : Fin 2 → ℝ, (∀ j, 6 < v j) →
    let lists : (Fin 2 → Bool) → PWRegistration 7 2 :=
      fun b j => if b j then PWDept 7 2 j.val else ∅
    ∀ b : Fin 2 → Bool, PWRegLegal (lists b) ∧
      (PWRegSuccess (lists b) ↔ b 0 = true ∨ b 1 = true) ∧
      ((∀ j (t : Bool), PWRegPayoff v (lists (Function.update b j t)) j ≤
          PWRegPayoff v (lists b) j) ↔ b 0 ≠ b 1)

end ProtectiveWithdrawal.Cards
