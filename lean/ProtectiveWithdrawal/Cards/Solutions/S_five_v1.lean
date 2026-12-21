module

public import ProtectiveWithdrawal.Cards.Theorems.T_five
public import ProtectiveWithdrawal.Cards.Theorems.T_shift_freq
public import ProtectiveWithdrawal.Cards.Theorems.T_low_dates
public import ProtectiveWithdrawal.Cards.Theorems.T_rate_need
public import ProtectiveWithdrawal.Cards.Theorems.T_block_policy
public import ProtectiveWithdrawal.Cards.Theorems.T_block_queue
public import ProtectiveWithdrawal.Cards.Theorems.T_spacing
public import ProtectiveWithdrawal.Cards.Theorems.T_exact_blocks
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private def enoughShifts (e : ℕ → PWReader 2) : Prop :=
  ∀ (i : PWReader 2) (s t : ℕ), 3 * t ≤ 5 *
    (∑ d ∈ Finset.Ico s (s + t), if i ∈ PWActive (e d) then 1 else 0) + 9

private lemma firstFour {e : ℕ → PWReader 2} (h : enoughShifts e)
    (i : PWReader 2) (s : ℕ) : ∃ u < 4, i ∈ PWActive (e (s + u)) := by
  have count := h i s 4
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at count
  by_contra missing
  have zero : (∑ u ∈ Finset.range 4, if i ∈ PWActive (e (s + u)) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    exact ite_eq_right (fun hi => missing ⟨u, Finset.mem_range.mp hu, hi⟩)
  rw [zero] at count
  omega

/-- Two distinct dates with doubles would contribute two to the block sum. -/
private lemma distinctBlocks {z : ℕ → Option (PWReader 2)}
    (unique : ∀ j : ℕ, (∑ u ∈ Finset.range 10,
        if z (j * 10 + u) ≠ none then 1 else 0) ≤ 1)
    (s t : ℕ) (hst : s < t) (hs : z s ≠ none) (ht : z t ≠ none) :
    s / 10 * 10 + 10 ≤ t / 10 * 10 := by
  by_contra close
  have he : s / 10 * 10 + s % 10 = s := by omega
  have he' : s / 10 * 10 + t % 10 = t := by omega
  have ne : s % 10 ≠ t % 10 := by omega
  have sub : ({s % 10, t % 10} : Finset ℕ) ⊆ Finset.range 10 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    apply Finset.mem_range.mpr
    omega
  have bound : (∑ u ∈ ({s % 10, t % 10} : Finset ℕ),
      if z (s / 10 * 10 + u) ≠ none then 1 else 0) ≤ 1 :=
    (Finset.sum_le_sum_of_subset sub).trans (unique (s / 10))
  rw [Finset.sum_pair ne, he, he', ite_eq_left hs, ite_eq_left ht] at bound
  omega

/-- Low dates and doubles each cost at most three of the thirteen shifts.
They may overlap on a block's first date. -/
private lemma personalSlots (spacing : T_spacing) {e : ℕ → PWReader 2}
    (h : enoughShifts e) {z : ℕ → Option (PWReader 2)}
    (early : ∀ j u : ℕ, u < 10 → ∀ i, z (j * 10 + u) = some i →
      ∀ s < u, i ∉ PWActive (e (j * 10 + s)))
    (unique : ∀ j : ℕ, (∑ u ∈ Finset.range 10,
        if z (j * 10 + u) ≠ none then 1 else 0) ≤ 1)
    (i : PWReader 2) (S : ℕ → ℕ)
    (ordinary : ∀ t, t % 10 ≠ 0 → z t = none → i ∈ PWActive (e t) → S t = 1)
    (a : ℕ) : 7 ≤ ∑ t ∈ Finset.Ico a (a + 24), S t := by
  have delay (s : ℕ) (hs : z s ≠ none) : s / 10 * 10 ≤ s ∧ s ≤ s / 10 * 10 + 3 := by
    obtain ⟨j, hj⟩ : ∃ j, z s = some j := by
      cases eq : z s with
      | none => exact (hs eq).elim
      | some j => exact ⟨j, rfl⟩
    have eq : s / 10 * 10 + s % 10 = s := by omega
    have first := early (s / 10) (s % 10) (by omega) j (by rw [eq]; exact hj)
    obtain ⟨u, hu, work⟩ := firstFour h j (s / 10 * 10)
    have : ¬ u < s % 10 := fun lt => first u lt work
    omega
  have doubles := spacing.1 (fun s => z s ≠ none) (fun s => s / 10 * 10) 10 3
    delay (distinctBlocks unique) a 24 3 (by decide)
  have lows := spacing.1 (fun s => s % 10 = 0) (fun s => s) 10 0
    (fun _ _ => ⟨le_rfl, le_rfl⟩) (by intro s t lt hs ht; omega) a 24 3 (by decide)
  have compare : (∑ t ∈ Finset.Ico a (a + 24), if i ∈ PWActive (e t) then 1 else 0) ≤
      (∑ t ∈ Finset.Ico a (a + 24), S t) +
      (∑ t ∈ Finset.Ico a (a + 24), if t % 10 = 0 then 1 else 0) +
      (∑ t ∈ Finset.Ico a (a + 24), if z t ≠ none then 1 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    by_cases active : i ∈ PWActive (e t)
    · rw [ite_eq_left active]
      by_cases low : t % 10 = 0
      · rw [ite_eq_left low]; omega
      by_cases double : z t ≠ none
      · rw [ite_eq_left double]; omega
      rw [ordinary t low (not_ne_iff.mp double) active]
      omega
    · rw [ite_eq_right active]
      exact Nat.zero_le _
  have shifts := h i a 24
  omega

/-- Use the rotation's two-sided frequency bound. Start the blocks at
zero so a low date comes first, and leave the initial return slots idle.
A reader's first shift permits no earlier return by that reader in the
same block. The sharper queue estimate then applies. -/
theorem S_five_v1 (freq : T_shift_freq) (calendar : T_low_dates)
    (need : T_rate_need) (staff : T_block_policy) (queue : T_block_queue)
    (spacing : T_spacing) (realize : T_exact_blocks) : T_five := by
  let A := PWAuth (Finset.univ : Finset (PWReader 2))
  obtain ⟨_, _, rotation, allowed, window⟩ := freq.1 2 (by decide)
  obtain ⟨w, causal, roster⟩ := rotation 3 le_rfl A allowed window
  have shifts (a : PWStream 2) (ha : PWLegal 3 Finset.univ a) : enoughShifts (w a) :=
    fun i s t => ((roster a ha).2.2 i s t).2
  let low := fun _ : ℕ => ({0} : Finset ℕ)
  have dates (j : ℕ) : low j ⊆ Finset.range 10 ∧ (low j).card = 1 ∧
      ∀ u < 10, PWDemand (29 / 10) (j * 10 + u) ≤ (if u ∈ low j then 2 else 2 + 1) := by
    refine ⟨by simp [low], by simp [low], ?_⟩
    intro u hu
    rw [calendar.2.1, show (j * 10 + u) % 10 = u by omega]
    by_cases h : u = 0 <;> simp [low, h]
  have eligible (a : PWStream 2) (ha : PWLegal 3 Finset.univ a) (j : ℕ) (i : PWReader 2) :
      1 ≤ ∑ u ∈ Finset.range 10,
        if i ∈ PWActive (w a (j * 10 + u)) ∧ (2 ≤ (2 : ℕ) ∨ u ∉ low j) then 1 else 0 := by
    obtain ⟨u, hu, active⟩ := firstFour (shifts a ha) i (j * 10)
    let f := fun u => if i ∈ PWActive (w a (j * 10 + u)) ∧ (2 ≤ (2 : ℕ) ∨ u ∉ low j)
                      then 1 else 0
    have one : f u = 1 := ite_eq_left ⟨active, Or.inl le_rfl⟩
    exact one.ge.trans (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show u < 10 by omega)))
  obtain ⟨p, pc, plan⟩ := staff 2 3 5 1 (29 / 10) false w low (by decide)
    (by decide) le_rfl causal dates eligible
  have schedule : PWSchedule 2 3 (some 5) A 9 (29 / 10) (PWCover 24) p := by
    refine ⟨pc, ?_⟩
    intro a r ha hr offered
    obtain ⟨z, day, counts, _, sharp⟩ := plan a r ha hr
    obtain ⟨early, unique⟩ := sharp rfl le_rfl rfl
    obtain ⟨honor, loads, _⟩ := roster a ha
    refine ⟨?_, ?_, fun t => (day t).2.1, ?_⟩
    · intro t i ht
      rw [(day t).1]
      exact honor t i ht
    · rw [show (fun t => (p a r t).holder) = w a from funext fun t => (day t).1]
      change ∃ X, PWBoundedLoads (w a) X ((9 : ℕ) : ℝ) at loads
      rwa [Nat.cast_ofNat] at loads
    intro i
    let S := fun t => (p a r t).own i
    let Z := fun t => if z t = some i then 1 else 0
    have give (t) : (p a r t).give i = 0 := ((day t).2.2 i).1
    have cost (t) : (p a r t).first i - PWReturned r i t + PWReturned r i t ≤
        S t + 2 * Z t := by
      have avail : PWReturned r i t ≤ (p a r t).first i := by
        unfold PWReturned
        split
        · exact offered t i ‹_›
        · exact Nat.zero_le _
      rw [Nat.sub_add_cancel avail]
      exact ((day t).2.2 i).2.2.1
    have noReturn (j u : ℕ) (hu : u < 10) (hz : 0 < Z (j * 10 + u)) (v : ℕ) (hv : v < u) :
        PWReturned r i (j * 10 + v) = 0 := by
      have dbl : z (j * 10 + u) = some i := by
        by_contra hn
        simp [Z, hn] at hz
      apply ite_eq_right
      intro ret
      exact early j u hu i dbl v hv
        (((day (j * 10 + v)).2.2 i).2.2.2.1 (offered _ _ ret))
    have good (t) : t % 10 ≠ 0 → z t = none → i ∈ PWActive (w a t) → S t = 1 := by
      intro high
      exact ((day t).2.2 i).2.2.2.2.2 (fun h => high (Finset.mem_singleton.mp h))
    have slots := personalSlots spacing (shifts a ha) early unique i S good
    obtain ⟨initial, matching, alternate⟩ := counts i
    have test := queue 10 1 5 (by decide) (by decide)
      (fun t => (p a r t).first i - PWReturned r i t) S (PWReturned r i)
      (fun t => (p a r t).back i) Z cost (fun t => ((day t).2.2 i).2.1)
      initial matching alternate
    simp only [give, Nat.add_zero]
    exact test.2 rfl rfl rfl noReturn slots
  obtain ⟨q, exactPlan, returned⟩ := realize 2 3 5 A 9 (29 / 10) 24 10
    (by decide) (by decide) p schedule (by
      intro a r ha hr _
      obtain ⟨_, day, counts, _⟩ := plan a r ha hr
      exact ⟨fun t i => ((day t).2.2 i).1, fun j i => ((counts i).2.1 j).1⟩)
  let feasible := fun D : ℕ => ∃ p : PWTaskPolicy 2,
    PWSchedule 2 3 (some 5) A 9 (29 / 10) (PWExact D) p
  have fails : ¬ feasible 1 := by
    rintro ⟨p', hp'⟩
    exact need.2 A 9 p' hp'
  refine ⟨calendar.2.1, ⟨q, exactPlan, returned⟩, fails, ?_⟩
  classical
  have ok : 1 ≤ (24 : ℕ) ∧ feasible 24 := ⟨by decide, q, exactPlan⟩
  have existsD : ∃ D : ℕ, 1 ≤ D ∧ feasible D := ⟨24, ok⟩
  obtain ⟨pos, attained⟩ := Nat.find_spec existsD
  refine ⟨Nat.find existsD, ?_, Nat.find_min' existsD ok, attained,
    fun d hd works => Nat.find_min' existsD ⟨hd, works⟩⟩
  have ne : Nat.find existsD ≠ 1 := by
    intro eq
    exact fails (eq ▸ attained)
  omega

end ProtectiveWithdrawal.Cards
