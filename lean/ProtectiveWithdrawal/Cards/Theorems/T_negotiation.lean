module

public import ProtectiveWithdrawal.Cards.Definitions.D_registration_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Section 4.1, individual registration on the fifteen-cycle. Compare the
two equal-value equilibria with the unique zero outcome at unequal values.
Both signers gain one half from the same public lottery, even though the
selected department would gain by dropping its list after the draw. -/
def T_negotiation : Prop :=
  let H : PWRegistration 7 2 := fun j => if j = 0 then {0, 5, 10} else {3, 8, 13}
  let Z : PWRegistration 7 2 := fun _ => ∅
  let u : Fin 2 → ℝ := fun _ => 7 / 2
  let v : Fin 2 → ℝ := fun j => if j = 0 then 9 / 2 else 5 / 2
  let p : Fin 2 → ℝ := fun j => if j = 0 then 2 / 3 else 1 / 3
  let L : Fin 2 → PWRegistration 7 2 := fun i j => if j = i then PWDept 7 2 j.val else ∅
  (∀ S : PWRegistration 7 2, PWRegLegal S → PWRegSuccess S →
    6 ≤ (S 0).card + (S 1).card ∧
    ((S 0).card + (S 1).card = 6 →
      ((S 0).card = 0 ∧ (S 1).card = 6) ∨
      ((S 0).card = 3 ∧ (S 1).card = 3) ∨
      ((S 0).card = 6 ∧ (S 1).card = 0))) ∧
  (PWRegSuccess H ∧ PWRegPureNash u H ∧ PWRegPureNash u Z) ∧
  (∀ S : PWRegistration 7 2, PWRegLegal S → (∀ j, ((S j).card : ℝ) ≤ v j) →
    ¬ PWRegSuccess S) ∧
  (∀ S : PWRegistration 7 2, PWRegLegal S → ∀ j, S j ≠ ∅ →
    (v j < ((S j).card : ℝ) ∨ (∀ l, l ≠ j → ((S l).card : ℝ) ≤ v l)) →
    PWRegPayoff v S j < PWRegPayoff v (Function.update S j ∅) j) ∧
  (PWRegPureNash v Z ∧ (∀ S : PWRegistration 7 2, PWRegPureNash v S → ∀ j, S j = ∅) ∧
    (∀ (m : Fin 2 → ℕ) (w : ∀ j, Fin (m j) → ℝ)
      (x : ∀ j, Fin (m j) → Finset (PWReader 7)),
      (∀ j i, 0 < w j i) → (∀ j, (∑ i, w j i) = 1) →
      (PWRegMixedNash v w x ↔ ∀ j i, x j i = ∅))) ∧
  PWAuth (PWRegPool Z) 1 = {9} ∧
  PWAgreement v Finset.univ p L ∧
  (∀ j, (∑ i, p i * ((L i j).card : ℝ)) = (if j = 0 then 4 else 2) ∧
    PWRegExpected v p L j = 1 / 2) ∧
  (∀ i, PWRegPayoff v (L i) i < PWRegPayoff v (Function.update (L i) i ∅) i)

end ProtectiveWithdrawal.Cards
