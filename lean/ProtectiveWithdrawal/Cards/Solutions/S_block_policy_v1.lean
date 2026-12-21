module

public import ProtectiveWithdrawal.Cards.Theorems.T_block_policy
public import ProtectiveWithdrawal.Cards.Theorems.T_pairing
public import ProtectiveWithdrawal.Cards.Theorems.T_block_staff
public import ProtectiveWithdrawal.Cards.Theorems.T_spacing
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k : ℕ}

private def returnsIn (T : ℕ) (r : PWStream k) (j : ℕ) (i : PWReader k) : ℕ :=
  ∑ u ∈ Finset.range T, PWReturned r i (j * T + u)

private lemma pastBlocks {r s : PWStream k} {T j : ℕ}
    (h : ∀ t < (j + 1) * T, r t = s t) :
    ∀ v ≤ j, returnsIn T r v = returnsIn T s v := by
  intro v hv
  funext i
  apply Finset.sum_congr rfl
  intro u hu
  have ht : v * T + u < (j + 1) * T := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right T hv) (Finset.mem_range.mp hu)
  rw [PWReturned, PWReturned, h _ ht]

-- Both quota tables for block j depend only on refusals strictly before j*T.
private def previous (f : ℕ → PWReader k → ℕ) : ℕ → PWReader k → ℕ
  | 0 => fun _ => 0
  | j + 1 => f j

private lemma splitTotals {m : ℕ} (x b : PWReader k → ℕ)
    (h : ∀ i, b i ≤ x i) (he : (∑ i, b i) = (∑ i, x i) / 2)
    (hx : (∑ i, x i) ≤ 2 * m) :
    (∑ i, (x i - b i)) ≤ m ∧ (∑ i, b i) ≤ m := by
  have hs : (∑ i, (x i - b i)) + (∑ i, b i) = ∑ i, x i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (h i))
  omega

private lemma quotas (pairing : T_pairing) (spacing : T_spacing) (k L m : ℕ) (hL : 1 ≤ L) :
    let T := 2 * L * m
    ∃ l b : PWStream k → ℕ → PWReader k → ℕ,
      (∀ r s j, (∀ t < j * T, r t = s t) → l r j = l s j ∧ b r j = b s j) ∧
      ∀ r, PWLegal L Finset.univ r →
        (∀ j, (∑ i, l r j i) ≤ m ∧ (∑ i, b r j i) ≤ m) ∧
        (∀ i, b r 0 i = 0) ∧
        (∀ j i, l r (j + 1) i + b r (j + 1) i = returnsIn T r j i) ∧
        (∀ i a c, a ≤ c →
          2 * (∑ j ∈ Finset.Ico a c, b r (j + 1) i) ≤
            (∑ j ∈ Finset.Ico a c, returnsIn T r j i) + (2 * k + 1 - 1)) := by
  intro T
  obtain ⟨f, hf, hs⟩ := pairing (2 * k + 1)
  let b (r : PWStream k) := previous (k := k) (f (returnsIn T r))
  let l (r : PWStream k) (j : ℕ) (i : PWReader k) :=
    previous (returnsIn T r) j i - b r j i
  refine ⟨l, b, ?_, ?_⟩
  · intro r s j h
    cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      have hp := pastBlocks (T := T) (j := j) h
      have hb : b r (j + 1) = b s (j + 1) := hf _ _ j hp
      refine ⟨?_, hb⟩
      funext i
      change returnsIn T r j i - b r (j + 1) i = returnsIn T s j i - b s (j + 1) i
      rw [hb, hp j le_rfl]
  intro r hr
  obtain ⟨hcount, hint⟩ := hs (returnsIn T r)
  refine ⟨?_, fun _ => rfl, ?_, hint⟩
  · intro j
    cases j with
    | zero => simp [l, b, previous]
    | succ j =>
      exact splitTotals (returnsIn T r j) (f (returnsIn T r) j) (hcount j).1
        (hcount j).2 (spacing.2 k L m hL r hr j)
  · intro j i
    exact Nat.sub_add_cancel ((hcount j).1 i)

-- Flatten local actions. For a given block the two projections and their
-- statistics can then be read directly from the selected local action map.
private def flattenBlock {α : Type} (T : ℕ) (F : ℕ → ℕ → α) (t : ℕ) :=
  F (t / T) (t % T)

private lemma flattenAt {α : Type} {T : ℕ} (F : ℕ → ℕ → α) (j u : ℕ) (hu : u < T) :
    flattenBlock T F (j * T + u) = F j u := by
  have hT : 0 < T := Nat.zero_lt_of_lt hu
  rw [flattenBlock, Nat.add_comm (j * T), Nat.add_mul_div_right _ _ hT,
    Nat.div_eq_of_lt hu, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]

private lemma flattenSum {α : Type} (T : ℕ) (F : ℕ → ℕ → α) (j : ℕ) (g : α → ℕ) :
    (∑ u ∈ Finset.range T, g (flattenBlock T F (j * T + u))) =
      ∑ u ∈ Finset.range T, g (F j u) := by
  exact Finset.sum_congr rfl fun u hu => congrArg g (flattenAt F j u (Finset.mem_range.mp hu))

private lemma countAll (T : ℕ) (z : ℕ → Option (PWReader k)) (j : ℕ) :
    (∑ u ∈ Finset.range T, if z (j * T + u) ≠ none then 1 else 0) =
      ∑ i : PWReader k, ∑ u ∈ Finset.range T, if z (j * T + u) = some i then 1 else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  cases z (j * T + u) <;> simp

private def guarded (m : ℕ) (l : PWReader k → ℕ) : PWReader k → ℕ :=
  if (∑ i, l i) ≤ m then l else fun _ => 0

private lemma guardedBound (m : ℕ) (l : PWReader k → ℕ) : (∑ i, guarded m l i) ≤ m := by
  by_cases h : (∑ i, l i) ≤ m
  · simpa only [guarded, ite_eq_left h] using h
  · simp [guarded, h]

/-- Delay the pairing quotas by a block. Fix a staffing rule for every
block and every pair of quotas before observing either input. The guard
on low quotas never changes them on legal streams. -/
theorem S_block_policy_v1 (pairing : T_pairing) (staff : T_block_staff)
    (spacing : T_spacing) : T_block_policy := by
  intro k g L m rate mark w low hk hL hm hw T hlow helig
  have hT : 0 < T := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hL) hm
  obtain ⟨l, b, hcausal, hquota⟩ := quotas pairing spacing k L m hL
  let rules := fun (j : ℕ) (x y : PWReader k → ℕ) =>
    staff k T hk (fun u => PWDemand rate (j * T + u)) (low j) (guarded m x) y mark
      (hlow j).1 ((guardedBound m x).trans (hlow j).2.1.ge) (hlow j).2.2
  let plan := fun j x y => Classical.choose (rules j x y)
  let E := fun (a : PWStream k) (j u : ℕ) => w a (j * T + u)
  let F := fun (a r : PWStream k) (j : ℕ) => plan j (l r j) (b r j) (E a j)
  let p : PWTaskPolicy k := fun a r t => (flattenBlock T (F a r) t).1
  refine ⟨p, ?_, ?_⟩
  · intro a a' r r' t ha hr
    let j := t / T
    let u := t % T
    have ht : j * T + u = t := Nat.div_add_mod' t T
    have hstart : j * T ≤ t := (Nat.le_add_right (j * T) u).trans ht.le
    obtain ⟨hl, hb⟩ := hcausal r r' j (fun v hv => hr v (Nat.lt_of_lt_of_le hv hstart))
    change (plan j (l r j) (b r j) (E a j) u).1 =
      (plan j (l r' j) (b r' j) (E a' j) u).1
    rw [← hl, ← hb]
    apply congrArg Prod.fst
    apply (Classical.choose_spec (rules j (l r j) (b r j))).1
    intro s hs
    exact hw a a' (j * T + s) (fun v hv => ha v (by omega))
  intro a r ha hr
  obtain ⟨htot, hzero, hnext, hint⟩ := hquota r hr
  let z := fun t => (flattenBlock T (F a r) t).2
  refine ⟨z, ?_⟩
  intro d G
  have hlocal := fun j => (Classical.choose_spec (rules j (l r j) (b r j))).2
    (E a j) (fun i => (Nat.add_le_add_right (htot j).2 _).trans (helig a ha j i))
  have hZ (j : ℕ) (i : PWReader k) :
      G (fun t => if z t = some i then 1 else 0) j = b r j i :=
    (flattenSum T (F a r) j (fun x => if x.2 = some i then 1 else 0)).trans
      ((hlocal j).2.1 i).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have hd := (hlocal (t / T)).1 (t % T) (Nat.mod_lt t hT)
    simp only [E, Nat.div_add_mod' t T] at hd
    exact hd
  · intro i Z H R
    refine ⟨(hZ 0 i).trans (hzero i), ?_, ?_⟩
    · intro j
      have hguard : guarded m (l r (j + 1)) = l r (j + 1) :=
        ite_eq_left (htot (j + 1)).1
      constructor
      · calc
          G H (j + 1) = guarded m (l r (j + 1)) i + b r (j + 1) i :=
            (flattenSum T (F a r) (j + 1) (fun x => x.1.back i)).trans
              ((hlocal (j + 1)).2.1 i).2.1
          _ = G R j := by rw [hguard]; exact hnext j i
      · have hle : b r (j + 1) i ≤ ∑ v, b r (j + 1) v :=
          Finset.single_le_sum (f := b r (j + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact (hZ (j + 1) i).le.trans (hle.trans (htot (j + 1)).2)
    · intro x y hxy
      have he : (∑ j ∈ Finset.Ico x y, G Z (j + 1)) =
          ∑ j ∈ Finset.Ico x y, b r (j + 1) i :=
        Finset.sum_congr rfl (fun j _ => hZ (j + 1) i)
      rw [he]
      exact hint i x y hxy
  · intro hmark i j
    exact (((hlocal j).2.1 i).2.2 hmark).trans
      (flattenSum T (F a r) j (fun x => x.1.own i)).ge
  · intro hmark hk' hm'
    have hone := fun j => (htot j).2.trans hm'.le
    constructor
    · intro j u hu i hz
      have hz' : (F a r j u).2 = some i :=
        (congrArg Prod.snd (flattenAt (F a r) j u hu)).symm.trans hz
      exact (hlocal j).2.2 hmark hk' (hone j) u hu i hz'
    · intro j
      exact (countAll T z j).le.trans
        ((Finset.sum_congr rfl (fun i _ => hZ j i)).le.trans (hone j))

end ProtectiveWithdrawal.Cards
