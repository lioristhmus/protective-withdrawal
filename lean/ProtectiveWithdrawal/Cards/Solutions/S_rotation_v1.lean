module

public import ProtectiveWithdrawal.Cards.Theorems.T_rotation
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- At distance d this is the residue of -k*d, since -2k ≡ 1.
private def phaseAt (k d : ℕ) : ℕ :=
  if d % 2 = 1 then k + 1 + d / 2 else d / 2

private lemma phaseStep (k d d' : ℕ) (hd : d ≤ 2 * k)
    (hs : (d = 0 ∧ d' = 2 * k) ∨ d = d' + 1) :
    phaseAt k d' + (if d % 2 = 1 then 2 * k + 1 else 0) = phaseAt k d + k := by
  unfold phaseAt
  split_ifs <;> omega

/-- Reflect only the phase labels of §2.1 by taking its j = -i.
Then [k(j+t)] is the phase at distance i-t. The working pair (-t,1-t)
now occupies (t-1,t) in the fixed clockwise order, so we pay t.
Bound the true loads by these phases. For necessity, one endpoint
of the paid edge must work again in the next round. -/
theorem S_rotation_v1 : T_rotation := by
  unfold T_rotation
  intro k hk dist rot
  constructor
  · have advance (t : ℕ) :
        (rot (t + 1)).val = (rot t).val + 1 ∨
        ((rot t).val = 2 * k ∧ (rot (t + 1)).val = 0) := by
      dsimp only [rot]
      rw [Nat.add_mod t 1, Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega)]
      by_cases h : t % (2 * k + 1) = 2 * k
      · right
        exact ⟨h, by rw [h, Nat.mod_self]⟩
      · left
        have := Nat.mod_lt t (show 0 < 2 * k + 1 by omega)
        exact Nat.mod_eq_of_lt (by omega)
    have range (t : ℕ) (i : Fin (2 * k + 1)) : dist (rot t) i ≤ 2 * k := by
      dsimp only [dist]
      split <;> omega
    let phase (t : ℕ) (i : Fin (2 * k + 1)) := phaseAt k (dist (rot t) i)
    have bounded (t i) : phase t i ≤ 2 * k := by
      have := range t i
      unfold phase phaseAt
      split <;> omega
    have step (t i) : phase (t + 1) i +
        (if dist (rot t) i % 2 = 1 then 2 * k + 1 else 0) = phase t i + k := by
      apply phaseStep k _ _ (range t i)
      have := advance t
      dsimp only [dist]
      split_ifs <;> omega
    let X : ℕ → Fin (2 * k + 1) → ℕ :=
      Nat.rec (motive := fun _ => Fin (2 * k + 1) → ℕ) (fun _ => 0)
        (fun t x i => x i + k - (if dist (rot t) i % 2 = 1 then 2 * k + 1 else 0))
    have update (t i) : X (t + 1) i = X t i + k -
        (if dist (rot t) i % 2 = 1 then 2 * k + 1 else 0) := rfl
    have dominates (t i) : X t i ≤ phase t i := by
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        rw [update]
        have := step t i
        omega
    exact ⟨phase, bounded, step, X, fun _ => rfl, update, dominates,
      fun t i => Nat.le_trans (dominates t i) (bounded t i)⟩
  · intro holder X update t
    let e := holder t
    let p : Fin (2 * k + 1) :=
      ⟨if e.val = 0 then 2 * k else e.val - 1, by split <;> omega⟩
    have hp : dist e p = 2 * k := by
      dsimp only [dist, p]
      split_ifs <;> omega
    have he : dist e e = 0 := by simp [dist]
    have again : dist (holder (t + 1)) e % 2 ≠ 1 ∨ dist (holder (t + 1)) p % 2 ≠ 1 := by
      by_cases hu : holder (t + 1) = e
      · left
        rw [hu, he]
        decide
      · have h : dist (holder (t + 1)) e = dist (holder (t + 1)) p + 1 := by
          dsimp only [dist, p]
          split_ifs <;> omega
        omega
    have two (i) (h₀ : dist e i % 2 ≠ 1) (h₁ : dist (holder (t + 1)) i % 2 ≠ 1) :
        2 * k ≤ X (t + 2) i := by
      rw [update (t + 1) i, update t i, ite_eq_right h₁, ite_eq_right h₀]
      omega
    rcases again with h | h
    · exact ⟨e, two e (by omega) h⟩
    · exact ⟨p, two p (by omega) h⟩

end ProtectiveWithdrawal.Cards
