module

public import ProtectiveWithdrawal.Cards.Theorems.T_window_lift
public import ProtectiveWithdrawal.Cards.Theorems.T_rotation
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Cast.Order.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- Reflection from zero stays below any nonnegative exact path
-- with the same sequence of allowance holders.
private lemma reflectedBelow {k : ℕ} (e : ℕ → PWReader k)
    (Y : ℕ → PWReader k → ℕ)
    (step : ∀ t i, Y (t + 1) i +
      (if PWDist (e t) i % 2 = 1 then 2 * k + 1 else 0) = Y t i + k)
    (bound : ∀ t i, Y t i ≤ 4 * k + 1) :
    ∃ X, PWBoundedLoads e X ↑(4 * k + 1 : ℕ) := by
  let X : ℕ → PWReader k → ℕ :=
    Nat.rec (motive := fun _ => PWReader k → ℕ) (fun _ => 0)
      (fun t x i => x i + k - (if PWDist (e t) i % 2 = 1 then 2 * k + 1 else 0))
  have update (t i) : X (t + 1) i = X t i + k -
      (if PWDist (e t) i % 2 = 1 then 2 * k + 1 else 0) := rfl
  have below (t i) : X t i ≤ Y t i := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      rw [update]
      have := step t i
      omega
  exact ⟨X, fun _ => rfl, update, fun t i => Nat.cast_le.mpr ((below t i).trans (bound t i))⟩

/-- Move the first eligible date to the front. After t+1 rounds the
dates used are the first t dates and one extra date, front (t+1).
If that extra date is still ahead of the rotation, serve the missing
date next. Compare the load to the reference path at time t plus the
increment for the extra date. -/
theorem S_window_lift_v1 (rotation : T_rotation) : T_window_lift := by
  unfold T_window_lift
  intro k g A hk _hg _allow window
  let rot (t : ℕ) : PWReader k := ⟨t % (2 * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  let pick (t : ℕ) (i : PWReader k) := t + Nat.find (window i t)
  have pick_lt (t i) : pick t i < t + g :=
    Nat.add_lt_add_left (Nat.find_spec (window i t)).1 t
  have eligible (t i) : rot (pick t i) ∈ A i := (Nat.find_spec (window i t)).2
  let front (a : PWStream k) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ) 0 fun t prev =>
      match a t with
      | some i => pick t i
      | none => max t prev
  have front_next (a t) : front a (t + 1) =
      match a t with
      | some i => pick t i
      | none => max t (front a t) := rfl
  have front_lower (a t) : t - 1 ≤ front a t := by
    cases t with
    | zero => exact Nat.zero_le _
    | succ t =>
      rw [front_next]
      split
      · exact Nat.le_add_right t _
      · exact le_max_left _ _
  let date (a : PWStream k) (t : ℕ) :=
    if front a t ≤ t - 1 then front a (t + 1) else t - 1
  let policy : PWPolicy k := fun a t => rot (date a t)
  have causal : PWCausal policy := by
    intro a b t hab
    have same (u : ℕ) (hu : u ≤ t + 1) : front a u = front b u := by
      induction u with
      | zero => rfl
      | succ u ih =>
        rw [front_next, front_next, hab u (by omega), ih (by omega)]
    unfold policy date
    rw [same t (by omega), same (t + 1) le_rfl]
  refine ⟨policy, causal, ?_⟩
  intro a legal
  -- At each request all earlier advances are fully repaid.
  have ready (t : ℕ) (ht : a t ≠ none) : front a t ≤ t - 1 := by
    suffices ∀ s ≤ t, front a s ≤ t - 1 from this t le_rfl
    intro s hs
    induction s with
    | zero => exact Nat.zero_le _
    | succ s ih =>
      rw [front_next]
      cases h : a s with
      | none => exact max_le (by omega) (ih (by omega))
      | some i =>
        have gap := legal.2 s t (by omega) (by simp [h]) ht
        have := pick_lt s i
        change pick s i ≤ t - 1
        omega
  have honors (t i) (h : a t = some i) : policy a t ∈ A i := by
    have hr := ready t (by simp [h])
    unfold policy date
    rw [ite_eq_left hr, front_next, h]
    exact eligible t i
  obtain ⟨phase, phase_bound, phase_step, _⟩ := (rotation k hk).1
  let P (t : ℕ) (i : PWReader k) := phase t i + (k + 1)
  let D (u : ℕ) (i : PWReader k) :=
    if PWDist (rot u) i % 2 = 1 then 2 * k + 1 else 0
  have base (t i) : P (t + 1) i + D t i = P t i + k := by
    have h : phase (t + 1) i + D t i = phase t i + k := phase_step t i
    unfold P
    omega
  let Y (s : ℕ) (i : PWReader k) :=
    match s with
    | 0 => P 0 i
    | t + 1 => P t i + k - D (front a (t + 1)) i
  have advance (t i) : Y (t + 1) i + D (front a (t + 1)) i = P t i + k := by
    have hd : D (front a (t + 1)) i ≤ 2 * k + 1 := by
      unfold D
      split <;> omega
    apply Nat.sub_add_cancel
    unfold P
    omega
  have bound (t i) : Y t i ≤ 4 * k + 1 := by
    cases t with
    | zero =>
      change P 0 i ≤ _
      unfold P
      have := phase_bound 0 i
      omega
    | succ t =>
      have h := advance t i
      unfold P at h
      have := phase_bound t i
      omega
  have rejoin (t i) (hr : front a t ≤ t - 1) : Y t i = P t i := by
    cases t with
    | zero => rfl
    | succ t =>
      have he : front a (t + 1) = t := by
        have := front_lower a (t + 1)
        omega
      have h := advance t i
      rw [he] at h
      have := base t i
      omega
  have step (t i) : Y (t + 1) i + D (date a t) i = Y t i + k := by
    unfold date
    by_cases hr : front a t ≤ t - 1
    · rw [ite_eq_left hr, rejoin t i hr]
      exact advance t i
    · have hn : a t = none := by
        by_contra h
        exact hr (ready t h)
      have he : front a (t + 1) = front a t := by
        rw [front_next, hn]
        exact max_eq_right (by omega)
      rw [ite_eq_right hr]
      have h := advance t i
      rw [he] at h
      cases t with
      | zero => exact False.elim (hr le_rfl)
      | succ t =>
        rw [Nat.add_sub_cancel]
        have := advance t i
        have := base t i
        omega
  exact ⟨honors, reflectedBelow (policy a) Y step bound, Y, step, bound⟩

end ProtectiveWithdrawal.Cards
