module

public import ProtectiveWithdrawal.Cards.Theorems.T_three_common
public import ProtectiveWithdrawal.Cards.Theorems.T_oldest
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private def canServe (F H : ℕ → PWReader 1) (s d : ℕ) : Bool :=
  decide (F d ≠ H s)

private def commonQueue (F H : ℕ → PWReader 1) : ℕ → Finset ℕ :=
  Nat.rec ∅ fun t q => PWAfter q (PWFront q (canServe F H t)) t true

private def commonPick (F H : ℕ → PWReader 1) (t : ℕ) : Option ℕ :=
  PWFront (commonQueue F H t) (canServe F H t)

private lemma waiting (F H : ℕ → PWReader 1) :
    PWWaiting (fun _ => true) (canServe F H) (commonQueue F H) (commonPick F H) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

private lemma pickCongr (h : T_oldest) (F G H K : ℕ → PWReader 1) (t : ℕ)
    (hf : ∀ s ≤ t, F s = G s) (hh : H t = K t)
    (hq : commonQueue F H t = commonQueue G K t) :
    commonPick F H t = commonPick G K t := by
  have he := (h.2.1 _ _ _ _ (waiting F H)).1 t
  have hp : ((commonQueue F H t).filter fun d => canServe F H t d = true) =
      ((commonQueue G K t).filter fun d => canServe G K t d = true) := by
    rw [← hq]
    ext d
    by_cases hd : d ∈ commonQueue F H t
    · rw [Finset.mem_filter, Finset.mem_filter]
      simp only [canServe, hf d (Finset.mem_range.mp (he hd)).le, hh]
    · simp [hd]
  unfold commonPick PWFront
  rw [hp]

private lemma commonCausal (h : T_oldest) (F G H K : ℕ → PWReader 1) (t : ℕ)
    (hf : ∀ s ≤ t, F s = G s) (hh : ∀ s ≤ t, H s = K s) :
    commonPick F H t = commonPick G K t := by
  apply pickCongr h F G H K t hf (hh t le_rfl)
  induction t with
  | zero => rfl
  | succ t ih =>
    have hf' : ∀ s ≤ t, F s = G s := fun s hs => hf s (by omega)
    have hq := ih hf' (fun s hs => hh s (by omega))
    have hp := pickCongr h F G H K t hf' (hh t (by omega)) hq
    rw [(waiting F H).2.2 t, (waiting G K).2.2 t, hp, hq]

variable {F H e : ℕ → PWReader 1}

private def roles (F H e : ℕ → PWReader 1) : Prop :=
  ∀ t, F t ∈ PWActive (e t) ∧ H t ∈ PWActive (e t) ∧ F t ≠ H t

private def upper (e : ℕ → PWReader 1) : Prop :=
  ∀ (i : PWReader 1) (s u : ℕ),
    3 * (∑ t ∈ Finset.Ico s (s + u), if i ∈ PWActive (e t) then 1 else 0) ≤
      2 * u + 5

-- Every day either offers service for d or has its original reader on duty.
-- On a source date of the same reader both contributions are present.
private lemma windowCount (hr : roles F H e) (d : ℕ) (I Q : Finset ℕ)
    (hq : Q ⊆ I) (hs : ∀ s ∈ Q, F s = F d) :
    I.card + Q.card ≤
      (∑ s ∈ I, if F d ∈ PWActive (e s) then 1 else 0) +
      (∑ s ∈ I, if canServe F H s d then 1 else 0) := by
  have left : (∑ s ∈ I, ((1 : ℕ) + (if s ∈ Q then 1 else 0))) = I.card + Q.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hq]
  rw [← left, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  obtain ⟨hf, hh, hne⟩ := hr s
  by_cases hmem : s ∈ Q
  · simp [hmem, canServe, ← hs s hmem, hf, hne]
  · by_cases he : F d = H s
    · simp [hmem, canServe, he, hh]
    · simp [hmem, canServe, he]

private lemma queueMono (h : T_oldest) (F H : ℕ → PWReader 1) {a b : ℕ}
    (hab : a ≤ b) : (commonQueue F H a).card ≤ (commonQueue F H b).card := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have hb := (h.2.1 _ _ _ _ (waiting F H)).2.1 b
    cases hp : commonPick F H b <;> simp [hp] at hb <;> omega

private lemma idleBound (h : T_oldest) (hr : roles F H e) (hu : upper e)
    (t : ℕ) (hp : commonPick F H t = none) :
    (commonQueue F H t).card ≤ 5 := by
  let Q := commonQueue F H t
  change Q.card ≤ 5
  by_cases hn : Q.Nonempty
  · let d := Q.min' hn
    have hd : d ∈ Q := Q.min'_mem hn
    have facts := h.2.1 _ _ _ _ (waiting F H)
    have hdt : d < t := Finset.mem_range.mp (facts.1 t hd)
    have hsub : Q ⊆ Finset.Ico d t := fun s hs =>
      Finset.mem_Ico.mpr ⟨Q.min'_le _ hs, Finset.mem_range.mp (facts.1 t hs)⟩
    have same (s : ℕ) (hs : s ∈ Q) : F s = H t := by
      have he := (h.1 Q (canServe F H t)).1.mp hp s hs
      simpa [canServe] using he
    have hc := windowCount hr d _ Q hsub (fun s hs => (same s hs).trans (same d hd).symm)
    have hw := hu (F d) d (t - d)
    rw [Nat.add_sub_of_le hdt.le] at hw
    have hb := (facts.2.2.1 t d hd).2
    have hm : (commonQueue F H (d + 1)).card ≤ Q.card := queueMono h F H hdt
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    rw [Nat.card_Ico, Finset.sum_eq_sum_Ico_succ_bot hdt
      (fun s => if canServe F H s d then (1 : ℕ) else 0)] at hc
    have he : canServe F H d d = true := decide_eq_true (hr d).2.2
    rw [ite_eq_left he] at hc
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private lemma queueBound (h : T_oldest) (hr : roles F H e) (hu : upper e) (t : ℕ) :
    (commonQueue F H t).card ≤ 6 := by
  induction t with
  | zero => simp [(waiting F H).1]
  | succ t ih =>
    have hb := (h.2.1 _ _ _ _ (waiting F H)).2.1 t
    cases hp : commonPick F H t with
    | none =>
      have := idleBound h hr hu t hp
      simp [hp] at hb
      omega
    | some d =>
      simp [hp] at hb
      omega

/-- Bound the queue at every idle day using the oldest pending date.
There are then enough opportunities for every entry in its next 21 days. -/
theorem S_three_common_v1 (h : T_oldest) : T_three_common := by
  refine ⟨commonPick, commonCausal h, ?_⟩
  intro F H e hr hu
  have facts := h.2.1 _ _ _ _ (waiting F H)
  constructor
  · intro t d hp
    obtain ⟨hd, he, _⟩ := (h.1 _ (canServe F H t)).2 d hp
    exact ⟨Finset.mem_range.mp (facts.1 t hd), of_decide_eq_true he⟩
  · have enough (d : ℕ) (_ : true = true) :
        (commonQueue F H (d + 1)).card ≤
          ∑ s ∈ Finset.Ico (d + 1) (d + 1 + 21), if canServe F H s d then 1 else 0 := by
      have hw := hu (F d) (d + 1) 21
      have hc := windowCount (F := F) (H := H) (e := e) hr d
        (Finset.Ico (d + 1) (d + 1 + 21)) ∅ (Finset.empty_subset _) (by simp)
      rw [Nat.card_Ico, Finset.card_empty] at hc
      have hb := queueBound (F := F) (H := H) (e := e) h hr hu (d + 1)
      omega
    exact fun d => facts.2.2.2 21 enough d rfl

end ProtectiveWithdrawal.Cards
