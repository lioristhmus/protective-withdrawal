module

public import ProtectiveWithdrawal.Cards.Definitions.D_registration_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Theorem 4.1. With all departments signing, success is possible exactly
when their total value covers the minimum cost. For the specified equal
values and a = r, every department must sign. A uniform draw assigning
the entire task to the selected department strictly benefits each in
expectation. Without commitment, zero registration is an equilibrium
and is unique even among independent mixed strategies. -/
def T_commitment : Prop :=
  ∀ k a r : ℕ, 1 ≤ k → 2 ≤ a → 3 ≤ r → r % 2 = 1 → 2 * k + 1 = r * (2 * a + 1) →
    (∀ v : Fin a → ℝ, (∀ j, 0 < v j) →
      (PWHasAgreement k v Finset.univ ↔ 2 * (r : ℝ) ≤ ∑ j, v j)) ∧
    (a = r → ∀ ε : ℝ, 0 < ε → ε < 1 / ((a : ℝ) - 1) →
      let v : Fin a → ℝ := fun _ => 2 + ε
      let p : Fin a → ℝ := fun _ => 1 / (a : ℝ)
      (∀ J : Finset (Fin a), PWHasAgreement k v J → J = Finset.univ) ∧
      (∃ S : Fin a → PWRegistration k a,
        (∀ i j, S i j = if j = i then PWDept k a j.val else ∅) ∧
        PWAgreement v Finset.univ p S ∧
        ∀ j, 0 < PWRegExpected v p S j) ∧
      PWRegPureNash v (fun _ => (∅ : Finset (PWReader k))) ∧
      (∀ S : PWRegistration k a, PWRegPureNash v S → ∀ j, S j = ∅) ∧
      (∀ (m : Fin a → ℕ) (w : ∀ j, Fin (m j) → ℝ)
         (x : ∀ j, Fin (m j) → Finset (PWReader k)),
        (∀ j i, 0 < w j i) → (∀ j, (∑ i, w j i) = 1) →
        (PWRegMixedNash v w x ↔ ∀ j i, x j i = ∅)))

end ProtectiveWithdrawal.Cards
