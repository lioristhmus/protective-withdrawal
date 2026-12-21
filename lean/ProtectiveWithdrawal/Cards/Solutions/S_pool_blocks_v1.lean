module

public import ProtectiveWithdrawal.Cards.Theorems.T_pool_blocks
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k : ℕ} (S : Finset (PWReader k))

private def available (t : ℕ) : ℕ := if PWAt k t ∈ S then 1 else 0

private def countFrom (t m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range m, available S (t + d)

private lemma countOffsets (t m : ℕ) :
    countFrom S t m = ((Finset.range m).filter fun d => PWAt k (t + d) ∈ S).card := by
  simp only [countFrom, available, Finset.sum_boole, Nat.cast_id]

-- Within one turn distinct offsets give distinct labels.
private lemma countWindow (t m : ℕ) (hm : m ≤ 2 * k + 1) :
    countFrom S t m = (PWWinSet S m t).card := by
  rw [countOffsets]
  refine Finset.card_bij (fun d _ => PWAt k (t + d)) ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd, hmem⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_inter.mpr ⟨hmem, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
  · intro d hd e he heq
    have hmod : t + d ≡ t + e [MOD 2 * k + 1] := congrArg Fin.val heq
    exact (Nat.ModEq.add_left_cancel' t hmod).eq_of_lt_of_lt
      ((Finset.mem_range.mp (Finset.mem_filter.mp hd).1).trans_le hm)
      ((Finset.mem_range.mp (Finset.mem_filter.mp he).1).trans_le hm)
  · intro i hi
    obtain ⟨hmem, him⟩ := Finset.mem_inter.mp hi
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp him
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, hmem⟩, rfl⟩

private lemma countAppend (t m n : ℕ) :
    countFrom S t (m + n) = countFrom S t m + countFrom S (t + m) n := by
  simp only [countFrom, Finset.sum_range_add, Nat.add_assoc]

private lemma countShift (t m : ℕ) :
    countFrom S t m + available S (t + m) = available S t + countFrom S (t + 1) m := by
  have one (u : ℕ) : countFrom S u 1 = available S u := by simp [countFrom]
  have h := countAppend S t 1 m
  rw [Nat.add_comm 1 m, countAppend, one, one] at h
  exact h

private lemma atIndex (i : PWReader k) : PWAt k i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private lemma fullTurn (t : ℕ) : countFrom S t (2 * k + 1) = S.card := by
  induction t with
  | zero =>
    rw [countWindow S 0 _ le_rfl]
    apply congrArg Finset.card
    ext i
    refine ⟨fun hi => (Finset.mem_inter.mp hi).1, fun hi => Finset.mem_inter.mpr ⟨hi, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt,
      by rw [Nat.zero_add, atIndex]⟩
  | succ t ih =>
    have he : PWAt k (t + (2 * k + 1)) = PWAt k t := Fin.ext (Nat.add_mod_right _ _)
    have h := countShift S t (2 * k + 1)
    rw [show available S (t + (2 * k + 1)) = available S t by simp only [available, he]] at h
    omega

private lemma lowerBound (g : ℕ) (hw : ∀ t, 3 ≤ countFrom S t g) (q t : ℕ) :
    3 * q ≤ countFrom S t (q * g) := by
  induction q generalizing t with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul q g, countAppend, Nat.mul_succ 3 q]
    exact Nat.add_le_add (ih t) (hw _)

private lemma residueMember (g : ℕ) (hw : ∀ t, countFrom S t g = 3) (i : PWReader k) :
    i ∈ S ↔ PWAt k (i.val % g) ∈ S := by
  have step (t : ℕ) : available S (t + g) = available S t := by
    have h := countShift S t g
    rw [hw, hw] at h
    omega
  have many (q : ℕ) : available S (i.val % g + g * q) = available S (i.val % g) := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, step, ih]
  have h := many (i.val / g)
  rw [Nat.mod_add_div] at h
  have mark (t : ℕ) : PWAt k t ∈ S ↔ available S t = 1 := by simp [available]
  have m := mark i.val
  rw [atIndex, h] at m
  exact m.trans (mark _).symm

private lemma repeatBlocks (g : ℕ) (hd : g ∣ 2 * k + 1)
    (hp : ∀ i : PWReader k, i ∈ S ↔ PWAt k (i.val % g) ∈ S) (q : ℕ) :
    countFrom S 0 (q * g) = q * countFrom S 0 g := by
  have reduce (t : ℕ) : PWAt k t ∈ S ↔ PWAt k (t % g) ∈ S := by
    have h := hp (PWAt k t)
    change PWAt k t ∈ S ↔ PWAt k (t % (2 * k + 1) % g) ∈ S at h
    rwa [Nat.mod_mod_of_dvd _ hd] at h
  have same (b : ℕ) : countFrom S (b * g) g = countFrom S 0 g := by
    rw [countOffsets, countOffsets]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro d _
    rw [Nat.zero_add, reduce (b * g + d), Nat.add_comm (b * g) d, Nat.add_mul_mod_self_right, ← reduce d]
  induction q with
  | zero => simp [countFrom]
  | succ q ih =>
    rw [Nat.succ_mul, countAppend, Nat.zero_add, same, ih, Nat.succ_mul]

/-- Partition one full turn starting at each t, keeping the first
block separate. At equality adjacent windows have equal counts, so
their exchanged endpoints have the same membership. -/
theorem S_pool_blocks_v1 : T_pool_blocks := by
  unfold T_pool_blocks
  intro k g r _hg hr hn S
  have hg : g ≤ 2 * k + 1 := by
    rw [hn]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right g hr
  constructor
  · intro h
    have hw (t : ℕ) : 3 ≤ countFrom S t g := by
      rw [countWindow S t g hg]
      exact h t
    have htotal (t : ℕ) : countFrom S t (r * g) = S.card := by rw [← hn, fullTurn]
    constructor
    · rw [← htotal 0]
      exact lowerBound S g hw r 0
    intro heq
    have exactCount (t : ℕ) : countFrom S t g = 3 := by
      have split : r * g = g + (r - 1) * g := by
        calc
          r * g = (1 + (r - 1)) * g := by rw [Nat.add_sub_of_le hr]
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      have total := htotal t
      rw [split, countAppend] at total
      have := lowerBound S g hw (r - 1) (t + g)
      have := hw t
      omega
    exact ⟨fun t => (countWindow S t g hg).symm.trans (exactCount t),
      residueMember S g exactCount⟩
  · intro hp
    have hd : g ∣ 2 * k + 1 := hn.symm ▸ dvd_mul_left g r
    have h := repeatBlocks S g hd hp r
    rw [← hn, fullTurn, countOffsets] at h
    simpa only [Nat.zero_add] using h

end ProtectiveWithdrawal.Cards
