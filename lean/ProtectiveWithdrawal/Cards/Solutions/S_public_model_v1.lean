module

public import ProtectiveWithdrawal.Cards.Theorems.T_public_model
public import ProtectiveWithdrawal.Cards.Theorems.T_roster
public import ProtectiveWithdrawal.Cards.Theorems.T_interval
public import ProtectiveWithdrawal.Cards.Theorems.T_rotation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Partition safe edges by the endpoint on break or by joint work.
Use the roster classification in both directions to pass between daily
equilibria and the break sets used in the capacity calculation. -/
theorem S_public_model_v1 (roster : T_roster) (interval : T_interval)
    (rotation : T_rotation) : T_public_model := by
  unfold T_public_model
  intro k hk allowance ha Reader pred dist cost optimal
  unfold T_roster at roster
  unfold T_interval at interval
  unfold T_rotation at rotation
  refine ⟨fun holder s => roster k hk holder allowance ha s, ?_, ?_, ?_⟩
  · intro s safe z c
    let off (i : Reader) : ℕ := if s i = false then 1 else 0
    let covered (i : Reader) : ℕ := if s i = true ∧ s (pred i) = true then 1 else 0
    have perm : (∑ i : Reader, off (pred i)) = ∑ i : Reader, off i := by
      refine Finset.sum_bij (fun i _ => pred i) (fun _ _ => Finset.mem_univ _) ?_ ?_
        (fun _ _ => rfl)
      · intro i _ j _ hij
        apply Fin.ext
        have h := congrArg Fin.val hij
        dsimp only [pred] at h
        split_ifs at h <;> omega
      · intro i _
        let j : Reader := ⟨if i.val = 2 * k then 0 else i.val + 1, by split <;> omega⟩
        refine ⟨j, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        by_cases h : i.val = 2 * k <;> simp [pred, j, h]
    have edge (i : Reader) : off i + off (pred i) + covered i = 1 := by
      have h := safe i
      cases hi : s i <;> cases hp : s (pred i) <;> simp [hi, hp, off, covered] at h ⊢
    have count : z + z + c = 2 * k + 1 := calc
      _ = ∑ i : Reader, (off i + off (pred i) + covered i) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, perm]
      _ = ∑ _i : Reader, (1 : ℕ) := Finset.sum_congr rfl fun i _ => edge i
      _ = _ := by simp [Reader]
    omega
  · intro s X initial update i
    exact interval k (2 * k + 1) (fun t => !s t i) (fun t => X t i)
      (initial i) (fun t => update t i)
  · intro B
    have classify (holder : Option Reader) (s : Reader → Bool) :
        optimal holder s ↔ ∃ e, holder = some e ∧ ∀ i, s i = false ↔ dist e i % 2 = 1 :=
      (roster k hk holder allowance ha s).1
    have recovery (s : Reader → Bool) (e : Reader)
        (pattern : ∀ i, s i = false ↔ dist e i % 2 = 1) (i : Reader) :
        (if !s i then 2 * k + 1 else 0) =
        (if dist e i % 2 = 1 then 2 * k + 1 else 0) := by
      cases h : s i <;> simp [← pattern i, h]
    constructor
    · rintro ⟨holder, s, X, daily, _initial, update, bound⟩
      have names (t : ℕ) := (classify (holder t) (s t)).mp (daily t)
      let e (t : ℕ) := Classical.choose (names t)
      have step (t i) : X (t + 1) i = X t i + k -
          (if dist (e t) i % 2 = 1 then 2 * k + 1 else 0) := by
        rw [update, recovery (s t) (e t) (Classical.choose_spec (names t)).2]
      obtain ⟨i, hi⟩ := (rotation k hk).2 e X step 0
      exact (Nat.cast_le.mpr hi).trans (bound (0 + 2) i)
    · intro hB
      let rot (t : ℕ) : Reader := ⟨t % (2 * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      let s (t : ℕ) (i : Reader) : Bool := if dist (rot t) i % 2 = 1 then false else true
      have pattern (t i) : s t i = false ↔ dist (rot t) i % 2 = 1 := by
        unfold s
        by_cases h : dist (rot t) i % 2 = 1 <;> simp [h]
      obtain ⟨_phase, _phaseBound, _advance, X, initial, update, _dominates, bound⟩ :=
        (rotation k hk).1
      refine ⟨fun t => some (rot t), s, X, ?_, initial, ?_, ?_⟩
      · intro t
        exact (classify _ _).mpr ⟨rot t, rfl, pattern t⟩
      · intro t i
        rw [recovery (s t) (rot t) (pattern t)]
        exact update t i
      · intro t i
        exact (Nat.cast_le.mpr (bound t i)).trans hB

end ProtectiveWithdrawal.Cards
