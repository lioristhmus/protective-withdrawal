module

public import ProtectiveWithdrawal.Cards.Theorems.T_oldest
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma frontSpec (q : Finset ℕ) (E : ℕ → Bool) :
    (PWFront q E = none ↔ ∀ d ∈ q, E d = false) ∧
    (∀ d, PWFront q E = some d →
      d ∈ q ∧ E d = true ∧ ∀ e ∈ q, E e = true → d ≤ e) := by
  let pool := q.filter fun d => E d = true
  by_cases h : pool.Nonempty
  · have eq : PWFront q E = some (pool.min' h) := dite_eq_left h
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp (Finset.min'_mem pool h)
    rw [eq]
    constructor
    · constructor
      · intro hno
        contradiction
      · intro hno
        have := hno _ hm
        simp [he] at this
    · intro d hd
      rw [← Option.some.inj hd]
      exact ⟨hm, he, fun e hem hee =>
        Finset.min'_le pool e (Finset.mem_filter.mpr ⟨hem, hee⟩)⟩
  · have eq : PWFront q E = none := dite_eq_right h
    rw [eq]
    refine ⟨iff_of_true rfl ?_, ?_⟩
    · intro d hd
      cases hd' : E d with
      | false => rfl
      | true => exact (h ⟨d, Finset.mem_filter.mpr ⟨hd, hd'⟩⟩).elim
    · intro d hd
      contradiction

variable {enter : ℕ → Bool} {eligible : ℕ → ℕ → Bool}
  {Q : ℕ → Finset ℕ} {svc : ℕ → Option ℕ}

private lemma stepMem (hw : PWWaiting enter eligible Q svc) (t d : ℕ) :
    d ∈ Q (t + 1) ↔ (d = t ∧ enter t = true) ∨ (d ∈ Q t ∧ svc t ≠ some d) := by
  rw [hw.2.2 t]
  cases svc t <;> cases enter t <;> simp [PWAfter] <;> grind

private lemma earlier (hw : PWWaiting enter eligible Q svc) :
    ∀ t, Q t ⊆ Finset.range t := by
  intro t
  induction t with
  | zero => simp [hw.1]
  | succ t ih =>
    intro d hd
    apply Finset.mem_range.mpr
    rcases (stepMem hw t d).mp hd with ⟨rfl, _⟩ | ⟨hm, _⟩
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (Finset.mem_range.mp (ih hm))

private lemma balance (hw : PWWaiting enter eligible Q svc) (t : ℕ) :
    (Q (t + 1)).card + (if svc t = none then 0 else 1) =
      (Q t).card + (if enter t then 1 else 0) := by
  have ht : t ∉ Q t := fun hm =>
    Nat.lt_irrefl _ (Finset.mem_range.mp (earlier hw t hm))
  rw [hw.2.2 t]
  cases hp : svc t with
  | none => cases enter t <;> simp [PWAfter, ht]
  | some e =>
    have he := ((frontSpec _ _).2 e ((hw.2.1 t).symm.trans hp)).1
    have ht' : t ∉ (Q t).erase e := fun hm => ht (Finset.mem_erase.mp hm).2
    have hcard := Finset.card_erase_add_one he
    cases enter t <;> simp [PWAfter, ht'] <;> omega

-- Include d itself in the rank. While d waits, the rank is positive.
private def rank (q : Finset ℕ) (d : ℕ) := q.filter fun e => e ≤ d

private lemma rankStep (hw : PWWaiting enter eligible Q svc)
    (t d : ℕ) (hd : d ∈ Q t) :
    (rank (Q (t + 1)) d).card + (if eligible t d then 1 else 0) ≤
      (rank (Q t) d).card := by
  have hdt := Finset.mem_range.mp (earlier hw t hd)
  have sub (x : ℕ) (hx : x ∈ rank (Q (t + 1)) d) :
      x ∈ rank (Q t) d ∧ svc t ≠ some x := by
    obtain ⟨hm, hxd⟩ := Finset.mem_filter.mp hx
    rcases (stepMem hw t x).mp hm with ⟨rfl, _⟩ | ⟨hxq, hxne⟩
    · omega
    · exact ⟨Finset.mem_filter.mpr ⟨hxq, hxd⟩, hxne⟩
  cases hel : eligible t d with
  | false =>
    exact Finset.card_le_card (show rank (Q (t + 1)) d ⊆ rank (Q t) d from
      fun x hx => (sub x hx).1)
  | true =>
    cases hp : svc t with
    | none =>
      have hn := (frontSpec _ _).1.mp ((hw.2.1 t).symm.trans hp) d hd
      simp [hel] at hn
    | some e =>
      obtain ⟨he, _, hmin⟩ := (frontSpec _ _).2 e ((hw.2.1 t).symm.trans hp)
      have hm : e ∈ rank (Q t) d := Finset.mem_filter.mpr ⟨he, hmin d hd hel⟩
      have hsub : rank (Q (t + 1)) d ⊆ (rank (Q t) d).erase e := by
        intro x hx
        obtain ⟨hxm, hxne⟩ := sub x hx
        exact Finset.mem_erase.mpr ⟨fun h => hxne (h.symm ▸ hp), hxm⟩
      exact (Nat.add_le_add_right (Finset.card_le_card hsub) 1).trans
        (Finset.card_erase_add_one hm).le

private lemma rankBound (hw : PWWaiting enter eligible Q svc) (t d : ℕ) (hd : d ∈ Q t) :
    enter d = true ∧
    (∑ s ∈ Finset.Ico (d + 1) t, if eligible s d then 1 else 0) +
      (rank (Q t) d).card ≤ (Q (d + 1)).card := by
  induction t with
  | zero => simp [hw.1] at hd
  | succ t ih =>
    rcases (stepMem hw t d).mp hd with ⟨rfl, he⟩ | ⟨hm, _⟩
    · refine ⟨he, ?_⟩
      rw [Finset.Ico_self, Finset.sum_empty, zero_add]
      exact Finset.card_filter_le _ _
    · obtain ⟨he, hb⟩ := ih hm
      have hdt := Finset.mem_range.mp (earlier hw t hm)
      refine ⟨he, ?_⟩
      rw [Finset.sum_Ico_succ_top (show d + 1 ≤ t from hdt)]
      have hs := rankStep hw t d hm
      omega

private lemma pending (hw : PWWaiting enter eligible Q svc) (t d : ℕ) (hd : d ∈ Q t) :
    enter d = true ∧
    (∑ s ∈ Finset.Ico (d + 1) t, if eligible s d then 1 else 0) + 1 ≤
      (Q (d + 1)).card := by
  obtain ⟨he, hb⟩ := rankBound hw t d hd
  have hp : 0 < (rank (Q t) d).card :=
    Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, le_rfl⟩⟩
  exact ⟨he, by omega⟩

private lemma onTime (hw : PWWaiting enter eligible Q svc) (D : ℕ)
    (h : ∀ d, enter d = true → (Q (d + 1)).card ≤
      ∑ s ∈ Finset.Ico (d + 1) (d + 1 + D), if eligible s d then 1 else 0)
    (d : ℕ) (he : enter d = true) :
    ∃ s, d < s ∧ s ≤ d + D ∧ svc s = some d := by
  by_contra hn
  have remains (k : ℕ) (hk : k ≤ D) : d ∈ Q (d + 1 + k) := by
    induction k with
    | zero => exact (stepMem hw d d).mpr (.inl ⟨rfl, he⟩)
    | succ k ih =>
      apply (stepMem hw (d + 1 + k) d).mpr
      exact .inr ⟨ih (by omega), fun hp => hn ⟨_, by omega, by omega, hp⟩⟩
  have hm := (pending hw _ _ (remains D le_rfl)).2
  have hb := h d he
  omega

-- Choose one service day for each actual entry. Two distinct dates can
-- never have the same chosen day since svc takes only one value per day.
private lemma coverWeights (D : ℕ)
    (h : ∀ d, enter d = true → ∃ s, d < s ∧ s ≤ d + D ∧ svc s = some d)
    (f : ℕ → ℕ) :
    PWCover D (fun d => if enter d then f d else 0)
      (fun t => ((svc t).map f).getD 0) := by
  intro a b _
  let day (d : ℕ) := if hd : enter d = true then (h d hd).choose else 0
  let dates := (Finset.Ico a b).filter fun d => enter d = true
  have spec (d : ℕ) (hd : d ∈ dates) :
      day d ∈ Finset.Ico (a + 1) (b + D) ∧ svc (day d) = some d := by
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hd
    obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hi
    obtain ⟨hl, hu, hs⟩ := (h d he).choose_spec
    simp only [day, dite_eq_left he]
    exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hs⟩
  rw [← Finset.sum_filter (fun d => enter d = true) f]
  refine Finset.sum_le_sum_of_injOn day ?_ ?_ ?_ (fun _ _ _ => Nat.zero_le _)
  · intro d hd e he hde
    exact Option.some.inj ((spec d hd).2.symm.trans
      ((congrArg svc hde).trans (spec e he).2))
  · intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
    exact (spec d hd).1
  · intro d hd
    simp [(spec d hd).2]

/-- Use the rank among pending dates to bound waiting time, then inject
source dates into service dates to obtain the weighted interval test. -/
theorem S_oldest_v1 : T_oldest := by
  refine ⟨frontSpec, ?_, fun D _ _ => coverWeights D⟩
  intro enter eligible Q svc hw
  exact ⟨earlier hw, balance hw, pending hw, onTime hw⟩

end ProtectiveWithdrawal.Cards
