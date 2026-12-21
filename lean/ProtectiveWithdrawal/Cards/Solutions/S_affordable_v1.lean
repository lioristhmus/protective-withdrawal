module

public import ProtectiveWithdrawal.Cards.Theorems.T_affordable
public import ProtectiveWithdrawal.Cards.Theorems.T_eligibility
public import ProtectiveWithdrawal.Cards.Theorems.T_odd_pool
public import ProtectiveWithdrawal.Cards.Theorems.T_outside_count
public import ProtectiveWithdrawal.Cards.Theorems.T_single_gaps
public import ProtectiveWithdrawal.Cards.Theorems.T_split_gaps
public import ProtectiveWithdrawal.Cards.Theorems.T_block_weight
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- Restrict a block decomposition both to admissible letters and to
-- the prescribed sum of their weights.
private lemma restrictedWords {α β : Type} {r s : ℕ}
    (e : α ≃ (Fin r → β)) (p : α → Prop) (q : β → Prop) (w : β → ℕ)
    (h : ∀ x, p x ↔ (∀ j, q (e x j)) ∧ (∑ j, w (e x j)) = s) :
    Nat.card {x // p x} = Nat.card {f : Fin r → {y // q y} // (∑ j, w (f j).val) = s} := by
  apply Nat.card_congr
  exact {
    toFun := fun x =>
      ⟨fun j => ⟨e x.val j, ((h _).mp x.property).1 j⟩, ((h _).mp x.property).2⟩
    invFun := fun f => ⟨e.symm (fun j => (f.val j).val), by
      apply (h _).mpr
      rw [e.apply_symm_apply]
      exact ⟨fun j => (f.val j).property, f.property⟩⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun f => by
      apply Subtype.ext
      funext j
      apply Subtype.ext
      exact congrFun (e.apply_symm_apply (fun i => (f.val i).val)) j
  }

private lemma countCriterion (elig : T_eligibility) {k a r : ℕ}
    (hk : 1 ≤ k) (ha : 2 ≤ a) (hn : 2 * k + 1 = r * (2 * a + 1))
    (S : Finset (PWReader k)) :
    (∃ B, PWFeasible (2 * a + 1) Finset.univ (PWAuth S) B) ↔ PWPoolCount r S := by
  have allowed : PWAllowable (PWAuth S) := fun _ _ he => (Finset.mem_filter.mp he).2
  rw [((elig k _ _ hk (by omega : 3 ≤ 2 * a + 1) allowed).1 Finset.univ).1]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ _)
    rw [hn, Nat.mul_comm r] at hi
    exact Nat.le_of_mul_le_mul_left hi (by omega)
  · intro h i _
    rw [hn, Nat.mul_comm r]
    exact Nat.mul_le_mul_left _ (h i)

/-- Convert feasibility to a count, then use the odd-gap criterion at
the smallest possible size. Each retained block endpoint contributes
one name, so half the remaining size is the weight of the word. -/
theorem S_affordable_v1 (elig : T_eligibility) (odd : T_odd_pool)
    (outside : T_outside_count) (single : T_single_gaps)
    (blocks : T_split_gaps) (weights : T_block_weight) : T_affordable := by
  classical
  intro k a r hk ha hr hodd hn
  let good := fun S : Finset (PWReader k) =>
    ∃ B, PWFeasible (2 * a + 1) Finset.univ (PWAuth S) B
  have hOut := (outside k a r hk ha hr hodd hn).1
  have rule (S : Finset (PWReader k)) (ho : PWOutside k a ⊆ S) :
      (good S → r + 1 ≤ (S \ PWOutside k a).card) ∧
      ((S \ PWOutside k a).card = r + 1 → (good S ↔ PWOddGaps S)) := by
    have hs := Finset.card_sdiff_add_card_eq_card ho
    have hc : good S ↔ PWPoolCount r S := countCriterion elig hk ha hn S
    obtain ⟨lower, test⟩ := odd k r hk (by omega) S
    constructor
    · intro h
      have := lower (hc.mp h)
      omega
    · intro h
      exact hc.trans (test (by omega))
  refine ⟨rule, ?_⟩
  obtain ⟨split, hs⟩ := blocks k a r hk ha hr hodd hn
  let p := fun S : Finset (PWReader k) =>
    PWOutside k a ⊆ S ∧ (S \ PWOutside k a).card = r + 1 ∧ good S
  let q := fun T : Finset (PWReader a) => PWAt a (2 * a) ∈ T ∧ PWOddGaps T
  let w := fun T : Finset (PWReader a) => T.card / 2
  have size (T : Finset (PWReader a)) (ht : q T) : T.card = 2 * w T + 1 := by
    have := (single a ha).1 T ht.1 ht.2
    unfold w
    omega
  have total (S : Finset (PWReader k)) (hq : ∀ j, q (split S j)) :
      (S \ PWOutside k a).card = r + 1 ↔ (∑ j, w (split S j)) = (r + 1) / 2 := by
    have ho := (hs S).2.1.mpr fun j => (hq j).1
    have hd := Finset.card_sdiff_add_card_eq_card ho
    have sum : S.card = 2 * (∑ j, w (split S j)) + r := by
      calc
        S.card = ∑ j, (split S j).card := (hs S).1
        _ = ∑ j, (2 * w (split S j) + 1) :=
          Finset.sum_congr rfl fun j _ => size _ (hq j)
        _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
    omega
  have criterion (S : Finset (PWReader k)) :
      p S ↔ (∀ j, q (split S j)) ∧ (∑ j, w (split S j)) = (r + 1) / 2 := by
    constructor
    · rintro ⟨ho, hd, hg⟩
      have gaps := ((hs S).2.2 ho).mp (((rule S ho).2 hd).mp hg)
      have hq : ∀ j, q (split S j) := fun j => ⟨(hs S).2.1.mp ho j, gaps j⟩
      exact ⟨hq, (total S hq).mp hd⟩
    · rintro ⟨hq, hw⟩
      have ho := (hs S).2.1.mpr fun j => (hq j).1
      have hd := (total S hq).mpr hw
      exact ⟨ho, hd, ((rule S ho).2 hd).mpr (((hs S).2.2 ho).mpr fun j => (hq j).2)⟩
  let letter := {T // q T}
  let wt := fun x : letter => w x.val
  have bounded (x : letter) : wt x ≤ a := by
    have h : x.val.card ≤ 2 * a + 1 := by simpa [PWReader] using x.val.card_le_univ
    change x.val.card / 2 ≤ a
    omega
  have fiber (t : ℕ) : Nat.card {x : letter // wt x = t} = Nat.choose (a + t) (2 * t) := by
    rw [← (single a ha).2 t]
    apply Nat.card_congr
    exact {
      toFun := fun x =>
        ⟨x.val.val, x.val.property.1, x.val.property.2, by
          rw [size _ x.val.property]
          exact congrArg (fun n => 2 * n + 1) x.property⟩
      invFun := fun T =>
        ⟨⟨T.val, T.property.1, T.property.2.1⟩, by
          change T.val.card / 2 = t
          have := T.property.2.2
          omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
  obtain ⟨formula, pos⟩ := weights letter wt a (fun t => Nat.choose (a + t) (2 * t))
    bounded fiber r ((r + 1) / 2)
  have positive := pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)) (by omega)
  have eq := restrictedWords split p q w criterion
  exact ⟨lt_of_lt_of_eq positive eq.symm, eq.trans formula⟩

end ProtectiveWithdrawal.Cards
