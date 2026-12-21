module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendix C.5, one tree. A finite population with departmental counts
admits weights for every available set. The mass is at most one, with a
lower bound whenever a member realizes the prescribed multiset of positive
counts. Enlarging the set increases mass weakly, and the power potential
of a department increases weakly if all new members charge it. -/
def T_charge_tree : Prop :=
  ∀ (L : Type) [Fintype L] (a v : ℕ), 1 ≤ a → 1 ≤ v →
    ∀ (d : L → Fin a → ℕ) (qs : List ℕ) (p : ℝ),
      qs.Pairwise (· ≥ ·) → (∀ n ∈ qs, 1 ≤ n ∧ n ≤ v) →
      1 ≤ p → (∀ n ∈ qs, p * (n : ℝ) ≤ v) →
      ∃ w : Finset L → L → ℝ,
        let F (A : Finset L) := ∑ l, w A l
        let C (A : Finset L) (j : Fin a) := ∑ l, w A l * ((d l j : ℝ) / (v : ℝ))
        (∀ A : Finset L, (∀ l, 0 ≤ w A l) ∧ (∀ l, 0 < w A l → l ∈ A) ∧
          F A ≤ 1 ∧
          (∀ l ∈ A, (Finset.univ.filter (fun j => 0 < d l j)).val.map (d l) =
            (qs : Multiset ℕ) → (a : ℝ) ^ (-((qs.sum : ℝ) / (v : ℝ))) ≤ F A)) ∧
        (∀ A B : Finset L, B ⊆ A → F B ≤ F A ∧
          ∀ j, (∀ l ∈ A, l ∉ B → 0 < d l j) →
            (F B)^p/p - (F B)^(p-1)*C B j ≤ (F A)^p/p - (F A)^(p-1)*C A j)

end ProtectiveWithdrawal.Cards
