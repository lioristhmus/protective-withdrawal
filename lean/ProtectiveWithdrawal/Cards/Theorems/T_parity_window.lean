module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix C.3. In a window of at most one turn, the available
positions cover every requester exactly when three increasing available
offsets alternate in parity. The starting position may be arbitrary. -/
def T_parity_window : Prop :=
  ∀ (k g : ℕ), 1 ≤ k → g ≤ 2 * k + 1 →
    ∀ (S : Finset (PWReader k)) (t : ℕ),
      PWPoolCount 1 (PWWinSet S g t) ↔
        ∃ x y z : ℕ, x < y ∧ y < z ∧ z < g ∧ x % 2 ≠ y % 2 ∧ y % 2 ≠ z % 2 ∧
          PWAt k (t + x) ∈ S ∧ PWAt k (t + y) ∈ S ∧ PWAt k (t + z) ∈ S

end ProtectiveWithdrawal.Cards
