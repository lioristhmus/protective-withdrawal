module

public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- With no requests, giving the allowance to t modulo 2k + 1 admits
phases in [0, 2k] that use all recovery. Starting loads at zero instead
gives reflected loads bounded by these phases. For any sequence of
holders and any starting loads, some load reaches at least 2k at the
end of each pair of consecutive rounds. -/
def T_rotation : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let dist (e i : Fin (2 * k + 1)) :=
      if e.val ≤ i.val then i.val - e.val else i.val + (2 * k + 1) - e.val
    let rot (t : ℕ) : Fin (2 * k + 1) :=
      ⟨t % (2 * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    (∃ phase : ℕ → Fin (2 * k + 1) → ℕ,
      (∀ t i, phase t i ≤ 2 * k) ∧
      (∀ t i, phase (t + 1) i +
        (if dist (rot t) i % 2 = 1 then 2 * k + 1 else 0) = phase t i + k) ∧
      ∃ X : ℕ → Fin (2 * k + 1) → ℕ,
        (∀ i, X 0 i = 0) ∧
        (∀ t i, X (t + 1) i = X t i + k -
          (if dist (rot t) i % 2 = 1 then 2 * k + 1 else 0)) ∧
        (∀ t i, X t i ≤ phase t i) ∧
        (∀ t i, X t i ≤ 2 * k)) ∧
    (∀ (holder : ℕ → Fin (2 * k + 1)) (X : ℕ → Fin (2 * k + 1) → ℕ),
      (∀ t i, X (t + 1) i = X t i + k -
        (if dist (holder t) i % 2 = 1 then 2 * k + 1 else 0)) →
      ∀ t, ∃ i, 2 * k ≤ X (t + 2) i)

end ProtectiveWithdrawal.Cards
