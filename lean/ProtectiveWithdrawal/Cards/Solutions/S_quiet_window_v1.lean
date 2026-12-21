module

public import ProtectiveWithdrawal.Cards.Theorems.T_quiet_window
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k : ℕ}

private def QPath (h : ℕ → PWReader k) (X : ℕ → PWReader k → ℕ) : Prop :=
  ∀ t i, X (t+1) i + (if PWDist (h t) i % 2 = 1 then 2*k+1 else 0) = X t i + k

private def QBox (x : PWReader k → ℕ) : Prop :=
  ∀ i, k + 1 ≤ x i ∧ x i ≤ 3*k+1

variable {h q : ℕ → PWReader k} {X Y : ℕ → PWReader k → ℕ}

-- If the top is never reached, every two days decrease the load strictly.
private lemma reachTop (step : QPath h X) (box : ∀ t, QBox (X t)) (i : PWReader k) :
    ∃ t, X t i = 3*k+1 := by
  by_contra absent
  have decrease (t : ℕ) : X (t+2) i < X t i := by
    have low := (box t i).1
    have high := (box (t+2) i).2
    have ne : X (t+2) i ≠ 3*k+1 := fun he => absent ⟨t+2, he⟩
    have a := step t i
    have b := step (t+1) i
    rw [show t+1+1 = t+2 by rfl] at b
    split_ifs at a b <;> omega
  have many (m : ℕ) : X (2*m) i + m ≤ X 0 i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ]
      have := decrease (2*m)
      omega
  have := many (X 0 i + 1)
  omega

private lemma distPair (e f : PWReader k) :
    (PWDist e f = 0 ∧ PWDist f e = 0) ∨ PWDist e f + PWDist f e = 2*k+1 := by
  unfold PWDist
  split_ifs <;> omega

-- The reader after f rests for f. If it cannot rest for e too,
-- the distance e to f must be odd or the last residue.
private lemma forcedParity (hk : 1 ≤ k) (e f : PWReader k)
    (no : ∀ i, PWDist e i % 2 = 1 → PWDist f i % 2 ≠ 1) :
    PWDist e f % 2 = 1 ∨ PWDist e f = 2*k := by
  let i : PWReader k := ⟨if f.val = 2*k then 0 else f.val + 1, by split <;> omega⟩
  have hf : PWDist f i = 1 := by
    dsimp only [PWDist, i]
    split_ifs <;> omega
  have he : PWDist e i % 2 ≠ 1 := fun hi => no i hi (by rw [hf])
  have nextDist : PWDist e i = PWDist e f + 1 ∨ PWDist e f = 2*k := by
    dsimp only [PWDist, i]
    split_ifs <;> omega
  omega

private lemma adjacent (hk : 1 ≤ k) (step : QPath h X) (box : ∀ t, QBox (X t))
    (t : ℕ) : PWDist (h t) (h (t+1)) = 1 ∨ PWDist (h (t+1)) (h t) = 1 := by
  have no (i) (hi : PWDist (h t) i % 2 = 1) (hj : PWDist (h (t+1)) i % 2 = 1) :
      False := by
    have a := step t i
    have b := step (t+1) i
    rw [show t+1+1 = t+2 by rfl] at b
    rw [ite_eq_left hi] at a
    rw [ite_eq_left hj] at b
    have := (box t i).2
    have := (box (t+2) i).1
    omega
  have ef := forcedParity hk (h t) (h (t+1)) no
  have fe := forcedParity hk (h (t+1)) (h t) (fun i hj hi => no i hi hj)
  have := distPair (h t) (h (t+1))
  omega

private lemma noTurn (hk : 1 ≤ k) (step : QPath h X) (box : ∀ t, QBox (X t))
    (t : ℕ) : h t ≠ h (t+2) := by
  intro back
  have works (i) (hi : PWDist (h t) i % 2 ≠ 1) (hj : PWDist (h (t+1)) i % 2 ≠ 1) :
      False := by
    have a := step t i
    have b := step (t+1) i
    rw [show t+1+1 = t+2 by rfl] at b
    have c := step (t+2) i
    rw [show t+2+1 = t+3 by rfl] at c
    rw [ite_eq_right hi] at a
    rw [ite_eq_right hj] at b
    rw [← back, ite_eq_right hi] at c
    have := (box t i).1
    have := (box (t+3) i).2
    omega
  have := distPair (h t) (h (t+1))
  rcases adjacent hk step box t with hf | hb
  · exact works (h t) (by simp [PWDist]) (by omega)
  · exact works (h (t+1)) (by omega) (by simp [PWDist])

private lemma direction (hk : 1 ≤ k) (step : QPath h X) (box : ∀ t, QBox (X t)) :
    (∀ t, PWDist (h t) (h (t+1)) = 1) ∨ (∀ t, PWDist (h (t+1)) (h t) = 1) := by
  rcases adjacent hk step box 0 with hf | hb
  · left
    intro t
    induction t with
    | zero => exact hf
    | succ t ih =>
      refine (adjacent hk step box (t+1)).resolve_right ?_
      intro rev
      rw [show t+1+1 = t+2 by rfl] at rev
      apply noTurn hk step box t
      apply Fin.ext
      unfold PWDist at ih rev
      split_ifs at ih rev <;> omega
  · right
    intro t
    induction t with
    | zero => exact hb
    | succ t ih =>
      refine (adjacent hk step box (t+1)).resolve_left ?_
      intro rev
      rw [show t+1+1 = t+2 by rfl] at rev
      apply noTurn hk step box t
      apply Fin.ext
      unfold PWDist at ih rev
      split_ifs at ih rev <;> omega

private lemma loadMod (step : QPath h X) (t : ℕ) (i : PWReader k) :
    X (t+1) i ≡ X t i + k [MOD 2*k+1] := by
  rw [← step t i]
  split <;> simp [Nat.ModEq]

private lemma agree {g : ℕ} (step : QPath h X) (other : QPath q Y) (start : Y 0 = X 0)
    (bx : QBox (X g)) (by' : QBox (Y g)) : Y g = X g := by
  funext i
  have same (r : ℕ) : Y r i ≡ X r i [MOD 2*k+1] := by
    induction r with
    | zero => rw [start]
    | succ r ih =>
      exact (loadMod other r i).trans ((ih.add_right k).trans (loadMod step r i).symm)
  apply (same g).eq_of_abs_lt
  have := bx i
  have := by' i
  rw [abs_lt]
  omega

private def prevQ (e : PWReader k) : PWReader k :=
  ⟨if e.val = 0 then 2*k else e.val - 1, by split <;> omega⟩

private def edgeQ (e : PWReader k) (x : PWReader k → ℕ) := x (prevQ e) + x e

private lemma edgeStep (step : QPath h X) (t : ℕ) (e : PWReader k) :
    edgeQ e (X (t+1)) + 1 = edgeQ e (X t) + (if h t = e then 2*k+1 else 0) := by
  have a := step t (prevQ e)
  have b := step t e
  unfold edgeQ
  by_cases he : h t = e
  · rw [ite_eq_left he]
    have hp : PWDist (h t) (prevQ e) = 2*k := by
      rw [he]
      dsimp only [PWDist, prevQ]
      split_ifs <;> omega
    have hz : PWDist (h t) e = 0 := by simp [he, PWDist]
    split_ifs at a b <;> omega
  · rw [ite_eq_right he]
    have hne : (h t).val ≠ e.val := fun hval => he (Fin.ext hval)
    have hn : PWDist (h t) e = PWDist (h t) (prevQ e) + 1 := by
      dsimp only [PWDist, prevQ]
      split_ifs <;> omega
    split_ifs at a b <;> omega

-- Omitting the first holder of q would leave that edge strictly behind.
private lemma appears {g : ℕ} (hg : 3 ≤ g) (step : QPath h X) (other : QPath q Y)
    (start : Y 0 = X 0) (finish : Y g = X g) :
    ∃ d < g, h d = q 0 := by
  by_contra miss
  have fall (d : ℕ) (hd : d < g) : edgeQ (q 0) (X (d+1)) + 1 = edgeQ (q 0) (X d) := by
    have ne : h d ≠ q 0 := fun he => miss ⟨d, hd, he⟩
    rw [edgeStep step, ite_eq_right ne, Nat.add_zero]
  have gap (d : ℕ) (hd : d+1 ≤ g) : edgeQ (q 0) (X (d+1)) < edgeQ (q 0) (Y (d+1)) := by
    induction d with
    | zero =>
      have first := edgeStep other 0 (q 0)
      rw [start, ite_eq_left rfl] at first
      have := fall 0 (by omega)
      omega
    | succ d ih =>
      have := ih (by omega)
      have := fall (d+1) (by omega)
      have := edgeStep other (d+1) (q 0)
      omega
  have strict := gap (g-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ g), finish] at strict
  exact (lt_irrefl _) strict

private lemma forward {e f : PWReader k} (hh : PWDist e f = 1) :
    f.val ≡ e.val + 1 [MOD 2*k+1] := by
  unfold PWDist at hh
  split at hh
  · rw [show f.val = e.val + 1 by omega]
  · rw [show e.val + 1 = f.val + (2*k+1) by omega]
    simp

private lemma shiftQ (k a b : ℕ) : ∃ u, a + u ≡ b [MOD 2*k+1] := by
  let n := 2*k+1
  have bound : a % n < n := Nat.mod_lt _ (Nat.succ_pos _)
  refine ⟨b + n - a % n, ((Nat.mod_modEq a n).symm.add_right _).trans ?_⟩
  rw [show a % n + (b + n - a % n) = b + n by omega]
  exact Nat.add_modEq_left_iff.mpr (dvd_refl n)

private lemma alignQ {A : PWReader k → Finset (PWReader k)} {g : ℕ}
    (dir : (∀ t, PWDist (h t) (h (t+1)) = 1) ∨ (∀ t, PWDist (h (t+1)) (h t) = 1))
    (hits : ∀ u i, ∃ d < g, h (u+d) ∈ A i) : PWWindow g A := by
  intro i t
  have place (j d : ℕ) (hd : d < g) (hm : h j ∈ A i)
      (cong : (h j).val ≡ t+d [MOD 2*k+1]) :
      ∃ r < g, (⟨(t+r) % (2*k+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : PWReader k) ∈ A i := by
    refine ⟨d, hd, ?_⟩
    have ident : (⟨(t+d) % (2*k+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : PWReader k) = h j := by
      apply Fin.ext
      exact Eq.trans (cong.symm : (t+d) % (2*k+1) = (h j).val % (2*k+1))
        (Nat.mod_eq_of_lt (h j).isLt)
    rw [ident]
    exact hm
  rcases dir with pos | neg
  · have walk (u d : ℕ) : (h (u+d)).val ≡ (h u).val + d [MOD 2*k+1] := by
      induction d with
      | zero => exact Nat.ModEq.rfl
      | succ d ih =>
        rw [← Nat.add_assoc, ← Nat.add_assoc]
        exact (forward (pos (u+d))).trans (ih.add_right 1)
    obtain ⟨u, hu⟩ := shiftQ k (h 0).val t
    have beginAt := (walk 0 u).trans hu
    rw [Nat.zero_add] at beginAt
    obtain ⟨d, hd, hm⟩ := hits u i
    exact place (u+d) d hd hm ((walk u d).trans (beginAt.add_right d))
  · have walk (u d : ℕ) : (h (u+d)).val + d ≡ (h u).val [MOD 2*k+1] := by
      induction d with
      | zero => exact Nat.ModEq.rfl
      | succ d ih =>
        rw [← Nat.add_assoc u d 1, Nat.add_comm d 1, ← Nat.add_assoc]
        exact ((forward (neg (u+d))).symm.add_right d).trans ih
    obtain ⟨u, hu⟩ := shiftQ k (t + (g-1)) (h 0).val
    have beginAt := Nat.ModEq.add_right_cancel' u ((walk 0 u).trans hu.symm)
    rw [Nat.zero_add] at beginAt
    obtain ⟨d, hd, hm⟩ := hits u i
    refine place (u+d) (g-1-d) (by omega) hm ?_
    apply Nat.ModEq.add_right_cancel' d
    rw [show t + (g-1-d) + d = t + (g-1) by omega]
    exact (walk u d).trans beginAt

/-- The interior forces a rotation by ruling out consecutive breaks
and three consecutive work days. At day g the two paths agree modulo
the cycle length and hence exactly. The edge sums then force a hit. -/
theorem S_quiet_window_v1 : T_quiet_window := by
  unfold T_quiet_window
  intro k g A B hk hg hb interior exactPath tail
  obtain ⟨h, X, path, inside, serve⟩ := tail
  have toBox (x) (hx : interior x) : QBox x := by
    intro i
    have hi : x i + k ≤ 4*k+1 := Nat.cast_le.mp (((hx i).2).trans hb)
    exact ⟨(hx i).1, by omega⟩
  have box : ∀ t, QBox (X t) := fun t => toBox _ (inside t)
  constructor
  · let i : PWReader k := ⟨0, Nat.succ_pos _⟩
    obtain ⟨t, ht⟩ := reachTop path box i
    apply le_antisymm hb
    have top := (inside t i).2
    rw [show X t i + k = 4*k+1 by omega] at top
    exact top
  · apply alignQ (direction hk path box)
    intro u i
    obtain ⟨q, Y, mem, start, other, finalBox⟩ := serve u i
    have shifted : QPath (fun d => h (u+d)) (fun d => X (u+d)) :=
      fun d j => path (u+d) j
    have finish := agree (g := g) shifted other start (box (u+g)) (toBox _ finalBox)
    obtain ⟨d, hd, he⟩ := appears hg shifted other start finish
    refine ⟨d, hd, ?_⟩
    change h (u+d) = q 0 at he
    rw [he]
    exact mem

end ProtectiveWithdrawal.Cards
