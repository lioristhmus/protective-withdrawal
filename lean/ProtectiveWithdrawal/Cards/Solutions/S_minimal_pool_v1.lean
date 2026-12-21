module

public import ProtectiveWithdrawal.Cards.Theorems.T_minimal_pool
public import ProtectiveWithdrawal.Cards.Theorems.T_eligibility
public import ProtectiveWithdrawal.Cards.Theorems.T_outside_count
public import ProtectiveWithdrawal.Cards.Theorems.T_window_class
public import ProtectiveWithdrawal.Cards.Theorems.T_pair_cost
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Apply the window criterion to the authorized members of each pool.
Subtract the outside readers and identify the resulting family with the
pair family by the identity on pools. -/
theorem S_minimal_pool_v1 (eligibility : T_eligibility) (outside : T_outside_count)
    (windows : T_window_class) (pairs : T_pair_cost) : T_minimal_pool := by
  unfold T_minimal_pool
  intro k a r hk ha hr hodd hn good
  have hout := (outside k a r hk ha hr hodd hn).1
  have classify (S : Finset (PWReader k)) (hs : PWOutside k a ⊆ S) :
      (good S → 2 * r ≤ (S \ PWOutside k a).card) ∧
      ((good S ∧ (S \ PWOutside k a).card = 2 * r) ↔
        ∃ j h : ℕ, j ≤ h ∧ h < a ∧ S = PWPair k a j h) := by
    have allow : PWAllowable (PWAuth S) :=
      fun _ _ he => (Finset.mem_filter.mp he).2
    have sharp : good S ↔ PWPoolWindow (2 * a + 1) S :=
      (eligibility k (2 * a + 1) (PWAuth S) hk (by omega) allow).2.2
    obtain ⟨lower, eq⟩ := windows k a r hk ha hr hodd hn S hs
    have size := Finset.card_sdiff_add_card_eq_card hs
    rw [hout] at size
    constructor
    · intro h
      have := lower (sharp.mp h)
      omega
    · have cardEq : (S \ PWOutside k a).card = 2 * r ↔ S.card = 3 * r := by omega
      exact (and_congr sharp cardEq).trans eq
  obtain ⟨count, cost⟩ := pairs k a r hk ha hr hodd hn
  refine ⟨classify, ?_, cost⟩
  apply Eq.trans _ count
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro S
  constructor
  · rintro ⟨hs, h⟩
    exact (classify S hs).2.mp h
  · intro h
    have hs : PWOutside k a ⊆ S := by
      obtain ⟨j, d, _, _, heq⟩ := h
      rw [heq]
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp he).2⟩
    exact ⟨hs, (classify S hs).2.mpr h⟩

end ProtectiveWithdrawal.Cards
