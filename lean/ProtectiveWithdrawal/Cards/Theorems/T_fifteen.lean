module

public import ProtectiveWithdrawal.Cards.Definitions.D_pools_v1
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Section 3.1 and Appendix A.2. On the fifteen-cycle, give the four
eligibility counts, the eligible sets for reader 1, and the sharp capacities.
With both departments excluded, a common policy at 29 handles any single
request, but recurrence for all readers needs spacing at least 15. At
spacing 5, count and exhibit the smallest repairs, both at some finite
capacity and at the original minimum of 29. -/
def T_fifteen : Prop :=
  let U := PWDept 7 2 0
  let V := PWDept 7 2 1
  let O := PWOutside 7 2
  let all : Finset (PWReader 7) := Finset.univ
  let four := O ∪ {0, 1, 2, 3}
  let six := O ∪ {0, 5, 10} ∪ {3, 8, 13}
  let good := fun S : Finset (PWReader 7) =>
    ∃ B : ℝ, PWFeasible 5 all (PWAuth S) B
  let sharp := fun S : Finset (PWReader 7) => PWMinimum 5 all (PWAuth S) 29
  let counts := fun (S : Finset (PWReader 7)) (a b : ℕ) =>
    (∀ i, (PWAuth S i).card = a ∨ (PWAuth S i).card = b) ∧
    (∃ i, (PWAuth S i).card = a) ∧ (∃ i, (PWAuth S i).card = b)
  (U = {0, 1, 5, 6, 10, 11} ∧ V = {2, 3, 7, 8, 12, 13} ∧ O = {4, 9, 14} ∧
    all \ U = O ∪ V ∧ all \ V = O ∪ U ∧ all \ (U ∪ V) = O) ∧
  ((∀ i, (PWAuth all i).card = 7) ∧ sharp all) ∧
  (counts (O ∪ V) 4 5 ∧ sharp (O ∪ V)) ∧
  (counts (O ∪ U) 4 5 ∧ sharp (O ∪ U)) ∧
  (counts O 1 2 ∧ ¬ good O ∧
    ∀ i, ¬ ∃ B : ℝ, PWFeasible 5 {i} (PWAuth O) B) ∧
  (PWAuth all 1 = {0, 3, 5, 7, 9, 11, 13} ∧
    PWAuth (O ∪ V) 1 = {3, 7, 9, 13} ∧ PWAuth (O ∪ U) 1 = {0, 5, 9, 11} ∧
    PWAuth O 1 = {9} ∧ PWDist (9 : PWReader 7) 1 % 2 = 1 ∧
    PWDist (9 : PWReader 7) 0 % 2 = 0) ∧
  (∃ p : PWPolicy 7, PWCausal p ∧ ∀ a : PWStream 7,
    (∀ s t, a s ≠ none → a t ≠ none → s = t) →
    (∀ S : Finset (PWReader 7), O ⊆ S → ∀ t i, a t = some i → p a t ∈ PWAuth S i) ∧
    ∃ X, PWBoundedLoads (p a) X 29) ∧
  (∀ g : ℕ, 3 ≤ g →
    ((∃ B : ℝ, PWFeasible g all (PWAuth O) B) ↔ 15 ≤ g) ∧
    (15 ≤ g → PWMinimum g all (PWAuth O) 29)) ∧
  ((∀ S, O ⊆ S → good S → 4 ≤ (S \ O).card) ∧
    (four \ O).card = 4 ∧ counts four 3 4 ∧ good four ∧ PWOddGaps four ∧
    Nat.card {S // O ⊆ S ∧ (S \ O).card = 4 ∧ good S} = 30 ∧
    ((1 + 3 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 3).coeff 2 = 30) ∧
  ((∀ S, O ⊆ S → sharp S → 6 ≤ (S \ O).card) ∧
    (six \ O).card = 6 ∧ six ∩ U = {0, 5, 10} ∧ six ∩ V = {3, 8, 13} ∧ sharp six ∧
    (∀ S, O ⊆ S → ((sharp S ∧ (S \ O).card = 6) ↔
      S = O ∪ U ∨ S = O ∪ V ∨ S = six)) ∧
    Nat.card {S // O ⊆ S ∧ sharp S ∧ (S \ O).card = 6} = 3)

end ProtectiveWithdrawal.Cards
