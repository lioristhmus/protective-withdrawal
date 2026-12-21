module

public import ProtectiveWithdrawal.Cards.Theorems.T_three_personal
public import ProtectiveWithdrawal.Cards.Theorems.T_shift_freq
public import ProtectiveWithdrawal.Cards.Theorems.T_spacing
public import ProtectiveWithdrawal.Cards.Theorems.T_oldest
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private abbrev Reader := PWReader 1
private abbrev Record := Finset ℕ × (ℕ → Reader)

private def outside (e : Reader) (avoid : Finset Reader) : Reader :=
  if h : (PWActive e \ avoid).Nonempty then (PWActive e \ avoid).min' h else 0

private lemma outside_spec (e : Reader) (avoid : Finset Reader)
    (hc : (PWActive e).card = 2) (ha : avoid.card ≤ 1) :
    outside e avoid ∈ PWActive e ∧ outside e avoid ∉ avoid := by
  have h : (PWActive e \ avoid).Nonempty :=
    Finset.sdiff_nonempty_of_card_lt_card (by omega)
  rw [outside, dite_eq_left h]
  exact Finset.mem_sdiff.mp (Finset.min'_mem _ h)

-- A record consists of waiting dates and the first reader recorded on
-- each past date. Values on the remainder of the timeline are immaterial.
private def ready (n : ℕ) (e : Reader) (r : Record) (d : ℕ) : Bool :=
  decide (n < 2 ∧ r.2 d ∈ PWActive e)

private def pickAt (n : ℕ) (e : Reader) (r : Record) : Option ℕ :=
  PWFront r.1 (ready n e r)

private def firstAt (n : ℕ) (e : Reader) (r : Record) : Reader :=
  if n = 2 then outside e (r.1.image r.2)
  else match pickAt n e r with
    | none => outside e ∅
    | some d => r.2 d

private def records (q : ℕ → ℕ) (e : ℕ → Reader) : ℕ → Record
  | 0 => (∅, fun _ => 0)
  | t + 1 =>
    let r := records q e t
    (PWAfter r.1 (pickAt (q t) (e t) r) t (decide (q t = 2)),
      fun d => if d = t then firstAt (q t) (e t) r else r.2 d)

private lemma records_agree (q : ℕ → ℕ) (a b : ℕ → Reader) (t : ℕ)
    (h : ∀ s < t, a s = b s) : records q a t = records q b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [records, records, ih (fun s hs => h s (by omega)), h t (by omega)]

private lemma recorded (q : ℕ → ℕ) (e : ℕ → Reader) (t d : ℕ) (hd : d < t) :
    (records q e t).2 d = firstAt (q d) (e d) (records q e d) := by
  induction t with
  | zero => omega
  | succ t ih =>
    change (if d = t then firstAt (q t) (e t) (records q e t)
      else (records q e t).2 d) = _
    by_cases heq : d = t
    · subst d
      rw [ite_eq_left rfl]
    · rw [ite_eq_right heq]
      exact ih (by omega)

-- On a low date with no service, all pending owners must be off shift.
private lemma idle_bound (e : Reader) (hc : (PWActive e).card = 2)
    (F : ℕ → Reader) (Q : Finset ℕ) (hinj : Set.InjOn F ↑Q)
    (hoff : ∀ d ∈ Q, F d ∉ PWActive e) : Q.card ≤ 1 := by
  have sub : Q.image F ⊆ Finset.univ \ PWActive e := by
    intro i hi
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hoff d hd⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, hc] at h
  exact h

private lemma queue_bound (oldest : T_oldest) (q : ℕ → ℕ)
    (hq : ∀ t, q t ≤ 2 ∧ q t + q (t + 1) ≤ 3)
    (e : ℕ → Reader) (hc : ∀ i : Reader, (PWActive i).card = 2)
    (F : ℕ → Reader) (Q : ℕ → Finset ℕ) (E : ℕ → ℕ → Bool) (P : ℕ → Option ℕ)
    (hw : PWWaiting (fun d => decide (q d = 2)) E Q P)
    (helig : ∀ t d, d < t → (E t d = true ↔ q t < 2 ∧ F d ∈ PWActive (e t)))
    (hfresh : ∀ t, q t = 2 → (Q t).card ≤ 1 → ∀ d ∈ Q t, F t ≠ F d) :
    ∀ t, (Q t).card ≤ 2 ∧ (q t = 2 → (Q t).card ≤ 1) ∧ Set.InjOn F ↑(Q t) := by
  obtain ⟨past, count, _, _⟩ := oldest.2.1 _ _ _ _ hw
  intro t
  induction t with
  | zero => simp [hw.1]
  | succ t ih =>
    have step (d : ℕ) (hd : d ∈ Q (t + 1)) :
        (d = t ∧ q t = 2) ∨ d ∈ Q t := by
      rw [hw.2.2 t] at hd
      cases hp : P t <;> rw [hp] at hd <;>
        by_cases ht : q t = 2 <;> simp [PWAfter, ht] at hd ⊢ <;> grind
    have inject : Set.InjOn F ↑(Q (t + 1)) := by
      intro d hd b hb heq
      rcases step d hd with ⟨rfl, hh⟩ | hdm <;> rcases step b hb with ⟨rfl, hk⟩ | hbm
      · rfl
      · exact (hfresh _ hh (ih.2.1 hh) _ hbm heq).elim
      · exact (hfresh _ hk (ih.2.1 hk) _ hdm heq.symm).elim
      · exact ih.2.2 hdm hbm heq
    have hcount := count t
    obtain ⟨hmax, hnext⟩ := hq t
    by_cases ht : q t = 2
    · have hsmall := ih.2.1 ht
      simp [ht] at hcount
      exact ⟨by omega, by omega, inject⟩
    · have hlow : q t < 2 := by omega
      have hsmall : (Q (t + 1)).card ≤ 1 := by
        by_cases hp : P t = none
        · have hempty := (oldest.1 _ _).1.mp ((hw.2.1 t).symm.trans hp)
          have hi : (Q t).card ≤ 1 := by
            apply idle_bound (e t) (hc _) F (Q t) ih.2.2
            intro d hd hwork
            have hgood := (helig t d (Finset.mem_range.mp (past t hd))).mpr ⟨hlow, hwork⟩
            have hbad := hempty d hd
            simp [hgood] at hbad
          simpa [ht, hp] using hcount.trans_le (by simpa [ht] using hi)
        · have htwo := ih.1
          simp [ht, hp] at hcount
          omega
      exact ⟨by omega, fun _ => hsmall, inject⟩

private lemma opportunities (spacing : T_spacing) (q : ℕ → ℕ)
    (hq : ∀ t, q t ≤ 2 ∧ q t + q (t + 1) ≤ 3)
    (e : ℕ → Reader) (F : ℕ → Reader) (E : ℕ → ℕ → Bool)
    (helig : ∀ t d, d < t → (E t d = true ↔ q t < 2 ∧ F d ∈ PWActive (e t)))
    (work : ∀ (i : Reader) (s : ℕ),
      11 ≤ ∑ t ∈ Finset.Ico s (s + 18), if i ∈ PWActive (e t) then 1 else 0)
    (d : ℕ) :
    2 ≤ ∑ t ∈ Finset.Ico (d + 1) (d + 1 + 18), if E t d then 1 else 0 := by
  have sep (s t : ℕ) (hst : s < t) (hs : q s = 2) (ht : q t = 2) : s + 2 ≤ t := by
    by_cases h : t = s + 1
    · subst t
      have := (hq s).2
      omega
    · omega
  have high := spacing.1 (fun t => q t = 2) (fun t => t) 2 0
    (fun _ _ => ⟨le_rfl, le_rfl⟩) sep (d + 1) 18 9 (by decide)
  have total :
      11 ≤ (∑ t ∈ Finset.Ico (d + 1) (d + 1 + 18), if q t = 2 then 1 else 0) +
        ∑ t ∈ Finset.Ico (d + 1) (d + 1 + 18), if E t d then 1 else 0 := by
    refine (work (F d) (d + 1)).trans ?_
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    by_cases ha : F d ∈ PWActive (e t)
    · by_cases hh : q t = 2
      · simp [ha, hh]
      · have hmax := (hq t).1
        have hd : d < t := (Finset.mem_Ico.mp ht).1
        have h := (helig t d hd).mpr ⟨by omega, ha⟩
        simp [ha, h]
    · simp [ha]
  omega

-- Choose both roles and the selected date from the same record. The
-- handover worker is always the other active reader.
private def decisions (q : ℕ → ℕ) (e : ℕ → Reader) (t : ℕ) :
    Reader × Reader × Option ℕ :=
  let r := records q e t
  let f := firstAt (q t) (e t) r
  (f, outside (e t) {f}, pickAt (q t) (e t) r)

/-- The waiting owners remain distinct because high days are separated
and leave at most two dates in the queue. Two eligible dates then suffice. -/
theorem S_three_personal_v1 (shift : T_shift_freq) (spacing : T_spacing)
    (oldest : T_oldest) : T_three_personal := by
  intro q hq
  refine ⟨decisions q, ?_, ?_⟩
  · intro a b t hab
    unfold decisions
    rw [records_agree q a b t (fun s hs => hab s hs.le), hab t le_rfl]
  intro e
  let F := fun t => firstAt (q t) (e t) (records q e t)
  let P := fun t => pickAt (q t) (e t) (records q e t)
  let Q := fun t => (records q e t).1
  let E := fun t => ready (q t) (e t) (records q e t)
  have hc : ∀ i : Reader, (PWActive i).card = 2 := (shift.1 1 le_rfl).1
  have hw : PWWaiting (fun d => decide (q d = 2)) E Q P :=
    ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨past, _, entry, delay⟩ := oldest.2.1 _ _ _ _ hw
  have helig (t d : ℕ) (hd : d < t) : E t d = true ↔ q t < 2 ∧ F d ∈ PWActive (e t) := by
    simp only [E, ready, decide_eq_true_eq, recorded q e t d hd, F]
  have chosen (t d : ℕ) (hp : P t = some d) :
      d < t ∧ q d = 2 ∧ q t < 2 ∧ F d ∈ PWActive (e t) ∧ F d = F t := by
    obtain ⟨hd, hy, _⟩ := (oldest.1 (Q t) (E t)).2 d hp
    have hdt := Finset.mem_range.mp (past t hd)
    obtain ⟨hlow, hactive⟩ := (helig t d hdt).mp hy
    refine ⟨hdt, of_decide_eq_true (entry t d hd).1, hlow, hactive, ?_⟩
    change pickAt (q t) (e t) (records q e t) = some d at hp
    unfold F
    symm; rw [firstAt, ite_eq_right (ne_of_lt hlow), hp]
    exact recorded q e t d hdt
  have free (t : ℕ) (ht : q t = 2) (hsmall : (Q t).card ≤ 1) :
      F t ∈ PWActive (e t) ∧ ∀ d ∈ Q t, F t ≠ F d := by
    have ha := outside_spec (e t) ((Q t).image (records q e t).2) (hc _)
      (Finset.card_image_le.trans hsmall)
    have heq : F t = outside (e t) ((Q t).image (records q e t).2) := by
      unfold F
      rw [firstAt, ite_eq_left ht]
    rw [heq]
    refine ⟨ha.1, ?_⟩
    intro d hd he
    exact ha.2 (Finset.mem_image.mpr
      ⟨d, hd, (recorded q e t d (Finset.mem_range.mp (past t hd))).trans he.symm⟩)
  have bound := queue_bound oldest q hq e hc F Q E P hw helig
    (fun t ht hsmall => (free t ht hsmall).2)
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have other := outside_spec (e t) {F t} (hc _) (by simp)
    refine ⟨?_, other.1, Ne.symm (fun h => other.2 (Finset.mem_singleton.mpr h))⟩
    change F t ∈ PWActive (e t)
    by_cases ht : q t = 2
    · exact (free t ht ((bound t).2.1 ht)).1
    cases hp : P t with
    | none =>
      change pickAt (q t) (e t) (records q e t) = none at hp
      unfold F
      rw [firstAt, ite_eq_right ht, hp]
      exact (outside_spec (e t) ∅ (hc _) (by simp)).1
    | some d =>
      obtain ⟨_, _, _, ha, he⟩ := chosen t d hp
      rw [← he]
      exact ha
  · intro t d hp
    obtain ⟨hd, hh, hl, _, he⟩ := chosen t d hp
    exact ⟨hd, hh, hl, he⟩
  · intro work d hd
    exact delay 18 (fun b _ => (bound (b + 1)).1.trans
      (opportunities spacing q hq e F E helig work b)) d (decide_eq_true hd)

end ProtectiveWithdrawal.Cards
