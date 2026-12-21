module

public import ProtectiveWithdrawal.Cards.Theorems.T_exchange
public import ProtectiveWithdrawal.Cards.Theorems.T_eligibility
public import ProtectiveWithdrawal.Cards.Theorems.T_odd_pool
public import ProtectiveWithdrawal.Cards.Theorems.T_window_class

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma exactGap (A : Finset (PWReader 7)) (m t₀ : ℕ)
    (miss : ∀ d : Fin m, PWAt 7 (t₀ + d.val) ∉ A)
    (hit : ∀ t : Fin 15, ∃ d : Fin (m + 1), PWAt 7 (t.val + d.val) ∈ A) :
    ∀ g : ℕ, (∀ t : ℕ, ∃ d : ℕ, d < g ∧ PWAt 7 (t + d) ∈ A) ↔ m + 1 ≤ g := by
  intro g
  constructor
  · intro h
    obtain ⟨d, hd, hdA⟩ := h t₀
    by_contra bad
    exact miss ⟨d, by omega⟩ hdA
  · intro hg t
    obtain ⟨d, hd⟩ := hit (PWAt 7 t)
    refine ⟨d.val, d.isLt.trans_le hg, ?_⟩
    have eq : PWAt 7 ((PWAt 7 t).val + d.val) = PWAt 7 (t + d.val) :=
      Fin.ext (Nat.mod_add_mod _ _ _)
    exact eq ▸ hd

private lemma exchangeAllowed (P : Finset (PWReader 7)) : PWAllowable (PWAuth P) :=
  fun _ _ he => (Finset.mem_filter.mp he).2

private lemma poolMinimum (elig : T_eligibility) (P : Finset (PWReader 7))
    (hc : PWPoolCount 3 P) : ∃ B : ℝ, PWMinimum 5 Finset.univ (PWAuth P) B := by
  obtain ⟨test, bound⟩ := (elig 7 5 _ (by decide) (by decide) (exchangeAllowed P)).1 Finset.univ
  have feasible := test.mpr fun i _ => Nat.mul_le_mul_left 5 (hc i)
  obtain ⟨B, hB, _⟩ := bound feasible
  exact ⟨B, hB⟩

/-- Check the finite sets and one period of starting positions. Apply
the count test to the common core and the window test to both rows. -/
theorem S_exchange_v1 (elig : T_eligibility) (odd : T_odd_pool)
    (windows : T_window_class) : T_exchange := by
  unfold T_exchange
  intro S first second hits
  have count : PWPoolCount 3 S := by
    unfold PWPoolCount S
    decide +kernel
  have oddS := ((odd 7 3 (by decide) (by decide) S).2 (by unfold S; decide +kernel)).mp count
  have firstAuth : PWAuth first 1 = {0, 3, 9, 11, 13} := by
    unfold first S
    decide +kernel
  have secondAuth : PWAuth second 1 = {0, 3, 5, 9, 13} := by
    unfold second S
    decide +kernel
  have missed : ∀ d : Fin 5, PWAt 7 (4 + d.val) ∉ PWAuth first 1 := by
    rw [firstAuth]
    decide +kernel
  have noHit (d : ℕ) (hd : d < 5) : PWAt 7 (4 + d) ∉ PWAuth first 1 := missed ⟨d, hd⟩
  have outside : PWOutside 7 2 ⊆ second := by
    unfold second S
    decide +kernel
  have pair : second = PWPair 7 2 0 1 := by
    unfold second S
    decide +kernel
  have window : PWPoolWindow 5 second :=
    ((windows 7 2 3 (by decide) (by decide) (by decide) rfl rfl second outside).2.mpr
      ⟨0, 1, by decide, by decide, pair⟩).1
  refine ⟨oddS, poolMinimum elig S count, ?_, ?_, firstAuth, secondAuth, noHit, ?_, ?_, ?_,
    window, ?_, (elig 7 5 _ (by decide) (by decide) (exchangeAllowed second)).2.2.mpr window⟩
  · unfold first S
    decide +kernel
  · unfold second S
    decide +kernel
  · exact exactGap _ 5 4 missed (by rw [firstAuth]; decide +kernel)
  · rw [secondAuth]
    exact exactGap _ 3 6 (by decide +kernel) (by decide +kernel)
  · unfold second S
    decide +kernel
  · have more : PWPoolCount 3 first := by
      intro i
      apply (count i).trans
      apply Finset.card_le_card
      intro e he
      obtain ⟨mem, dist⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem), dist⟩
    obtain ⟨B, hB⟩ := poolMinimum elig first more
    obtain ⟨lower, sharp⟩ := (elig 7 5 _ (by decide) (by decide) (exchangeAllowed first)).2
    refine ⟨B, hB, lt_of_le_of_ne (lower B hB) ?_⟩
    intro eq
    obtain ⟨d, hd, mem⟩ := sharp.mp (eq.symm ▸ hB) 1 4
    exact noHit d hd mem

end ProtectiveWithdrawal.Cards
