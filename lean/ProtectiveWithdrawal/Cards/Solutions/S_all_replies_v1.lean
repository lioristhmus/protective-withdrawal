module

public import ProtectiveWithdrawal.Cards.Theorems.T_all_replies
public import ProtectiveWithdrawal.Cards.Theorems.T_pack_proof
public import ProtectiveWithdrawal.Cards.Theorems.T_replies
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Equiv.List
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private def cube (x : PWRecState) : Prop := ∀ i, x i ≤ 4

private def quiet (S : PWRecState → Prop) (x : PWRecState) : Prop :=
  cube x ∧ ∃ e, S (PWRecStep x e)

private def target (n : ℕ) := quiet^[n] cube

private lemma target_succ (n : ℕ) : target (n+1) = quiet (target n) :=
  Function.iterate_succ_apply' quiet n cube

private def valid (n : ℕ) (x : PWRecState) (u : List (PWReader 7)) : Prop :=
  u.length = n ∧ PWRecSafe x u 6 ∧ target 5 (u.foldl PWRecStep x)

private lemma step_bound {x : PWRecState} {c : ℕ} (h : ∀ i, x i ≤ c) (e : PWReader 7) :
    ∀ i, PWRecStep x e i ≤ c + 2 := by
  intro i
  have hi := h i
  unfold PWRecStep
  split <;> omega

private lemma start_bound {x : PWRecState} {u : List (PWReader 7)}
    (h : PWRecSafe x u 6) : ∀ i, x i ≤ 6 := by
  cases u with
  | nil => exact h
  | cons _ _ => exact h.1

private lemma bump_mem (e : PWReader 7) : PWBump e ∈ PWBumps :=
  List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩

private lemma bump_cases {b : ℕ} (h : b ∈ PWBumps) : ∃ e, PWBump e = b := by
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
  exact ⟨e, rfl⟩

private lemma distinct : PWBumps.Nodup := by decide +kernel

private lemma injective_bump : Function.Injective PWBump := by
  intro a b
  exact List.inj_on_of_nodup_map (f := PWBump) distinct
    (List.mem_finRange a) (List.mem_finRange b)

-- At each vertex a branch has a unique first letter. Within that branch
-- the suffixes have no repetitions by the induction hypothesis.
private def branch (n x b : ℕ) : List (List ℕ) :=
  let y := PWPackedStep x b
  if PWPackedWithin y 6 then (PWPaths n y).map (b :: ·) else []

private lemma branch_mem {n x b : ℕ} {w : List ℕ} :
    w ∈ branch n x b ↔ PWPackedWithin (PWPackedStep x b) 6 = true ∧
      ∃ v ∈ PWPaths n (PWPackedStep x b), b :: v = w := by
  unfold branch
  dsimp only
  split
  · rename_i h
    rw [List.mem_map]
    exact ⟨fun hv => ⟨h, hv⟩, And.right⟩
  · rename_i h
    exact ⟨fun hw => (List.not_mem_nil hw).elim, fun hv => (h hv.1).elim⟩

private lemma paths_distinct (n x : ℕ) : (PWPaths n x).Nodup := by
  induction n generalizing x with
  | zero =>
    rw [PWPaths]
    split
    · exact List.nodup_singleton _
    · exact List.nodup_nil
  | succ n ih =>
    rw [PWPaths]
    change (PWBumps.flatMap (branch n x)).Nodup
    refine List.nodup_flatMap.mpr ⟨?_, distinct.imp ?_⟩
    · intro b _
      unfold branch
      dsimp only
      split
      · exact (ih _).map fun _ _ h => (List.cons.inj h).2
      · exact List.nodup_nil
    · intro a b hab w ha hb
      obtain ⟨v, _, hv⟩ := (branch_mem.mp ha).2
      obtain ⟨u, _, hu⟩ := (branch_mem.mp hb).2
      exact hab (List.cons.inj (hv.trans hu.symm)).1

-- PWLive tests the new state at every step. Include the current cube
-- test separately to match the zeroth iterate as well.
private lemma quiet_exact (pack : T_pack_proof) (n : ℕ) (x : PWRecState)
    (hx : ∀ i, x i ≤ 8) :
    (PWPackedWithin (PWPack x) 4 = true ∧ PWLive n (PWPack x) = true) ↔ target n x := by
  rw [pack.2.2.1 x hx 4 (by decide)]
  induction n generalizing x with
  | zero => exact ⟨And.left, fun h => ⟨h, rfl⟩⟩
  | succ n ih =>
    rw [target_succ, PWLive, List.any_eq_true]
    have link (h : cube x) (e : PWReader 7) :
        (PWPackedWithin (PWPackedStep (PWPack x) (PWBump e)) 4 &&
          PWLive n (PWPackedStep (PWPack x) (PWBump e))) = true ↔
          target n (PWRecStep x e) := by
      have hb : ∀ i, x i ≤ 6 := fun i => Nat.le_trans (h i) (by decide)
      rw [pack.2.1 x hb e, Bool.and_eq_true,
        pack.2.2.1 _ (step_bound hb e) 4 (by decide)]
      exact ih _ (step_bound hb e)
    constructor
    · rintro ⟨h, b, hb, hl⟩
      obtain ⟨e, rfl⟩ := bump_cases hb
      exact ⟨h, e, (link h e).mp hl⟩
    · rintro ⟨h, e, he⟩
      exact ⟨h, PWBump e, bump_mem e, (link h e).mpr he⟩

-- Check both directions with an arbitrary encoded word. The reverse
-- decoding also proves that every path really uses holder letters.
private lemma path_exact (pack : T_pack_proof) (n : ℕ) (x : PWRecState)
    (hx : ∀ i, x i ≤ 6) (w : List ℕ) :
    w ∈ PWPaths n (PWPack x) ↔ ∃ u, valid n x u ∧ u.map PWBump = w := by
  induction n generalizing x w with
  | zero =>
    have h8 : ∀ i, x i ≤ 8 := fun i => Nat.le_trans (hx i) (by decide)
    have accept : (PWPackedWithin (PWPack x) 4 && PWLive 5 (PWPack x)) = true ↔
        target 5 x := by
      rw [Bool.and_eq_true, quiet_exact pack 5 x h8]
    rw [PWPaths]
    constructor
    · intro h
      split at h
      · rename_i ht
        have hw := List.mem_singleton.mp h
        exact ⟨[], ⟨rfl, hx, accept.mp ht⟩, hw.symm⟩
      · exact False.elim (List.not_mem_nil h)
    · rintro ⟨u, ⟨hu, _, ht⟩, rfl⟩
      obtain rfl := List.length_eq_zero_iff.mp hu
      rw [ite_eq_left (accept.mpr ht)]
      exact List.mem_cons_self
  | succ n ih =>
    rw [PWPaths]
    change w ∈ PWBumps.flatMap (branch n (PWPack x)) ↔ _
    rw [List.mem_flatMap]
    have link (e : PWReader 7) :
        w ∈ branch n (PWPack x) (PWBump e) ↔
        (∀ i, PWRecStep x e i ≤ 6) ∧
          ∃ v ∈ PWPaths n (PWPack (PWRecStep x e)), PWBump e :: v = w := by
      rw [branch_mem, pack.2.1 x hx e, pack.2.2.1 _ (step_bound hx e) 6 (by decide)]
    constructor
    · rintro ⟨b, hb, hw⟩
      obtain ⟨e, rfl⟩ := bump_cases hb
      obtain ⟨hs, v, hv, he⟩ := (link e).mp hw
      obtain ⟨u, ⟨hu, hsafe, ht⟩, rfl⟩ := (ih _ hs v).mp hv
      exact ⟨e :: u, ⟨congrArg Nat.succ hu, ⟨hx, hsafe⟩, ht⟩, he⟩
    · rintro ⟨u, ⟨hu, hsafe, ht⟩, he⟩
      cases u with
      | nil => cases hu
      | cons e u =>
        rw [PWRecSafe] at hsafe
        have hs := start_bound hsafe.2
        exact ⟨PWBump e, bump_mem e, (link e).mpr ⟨hs, u.map PWBump,
          (ih _ hs _).mpr ⟨u, ⟨Nat.succ.inj hu, hsafe.2, ht⟩, rfl⟩, he⟩⟩

private lemma path_count (pack : T_pack_proof) (n : ℕ) (x : PWRecState)
    (hx : ∀ i, x i ≤ 6) :
    Nat.card {u // valid n x u} = (PWPaths n (PWPack x)).length := by
  let l := PWPaths n (PWPack x)
  let encode : {u // valid n x u} → ↥l.toFinset := fun u =>
    ⟨u.val.map PWBump, List.mem_toFinset.mpr
      ((path_exact pack n x hx _).mpr ⟨u.val, u.property, rfl⟩)⟩
  have bij : Function.Bijective encode := by
    constructor
    · intro a b h
      exact Subtype.ext (List.map_injective_iff.mpr injective_bump (congrArg Subtype.val h))
    · intro w
      obtain ⟨u, hu, he⟩ := (path_exact pack n x hx w.val).mp (List.mem_toFinset.mp w.property)
      exact ⟨⟨u, hu⟩, Subtype.ext he⟩
  exact (Nat.card_eq_of_bijective encode bij).trans
    ((Nat.card_eq_finsetCard l.toFinset).trans (List.toFinset_card_of_nodup (paths_distinct _ _)))

private def reply (f : PWReader 7) (u : List (PWReader 7)) : Prop :=
  u.length = 4 ∧ PWRecSafe 0 (f :: u) 6 ∧ target 5 ((f :: u).foldl PWRecStep 0)

private lemma reply_valid (f : PWReader 7) (u : List (PWReader 7)) :
    reply f u ↔ valid 4 (PWRecStep 0 f) u := by
  unfold reply valid
  rw [PWRecSafe, List.foldl_cons]
  exact ⟨fun h => ⟨h.1, h.2.1.2, h.2.2⟩,
    fun h => ⟨h.1, ⟨fun _ => Nat.zero_le _, h.2.1⟩, h.2.2⟩⟩

private lemma count_at_four (pack : T_pack_proof) (replies : T_replies) :
    Nat.card {u // reply 4 u} = 252 := by
  have hz : ∀ i, (0 : PWRecState) i ≤ 4 := fun _ => Nat.zero_le _
  have hstep : PWPack (PWRecStep 0 4) = PWPackedStep 0 (PWBump 4) :=
    (pack.2.1 0 (fun _ => Nat.zero_le _) 4).symm.trans
      (congrArg (fun z => PWPackedStep z (PWBump 4)) pack.1)
  have heq : PWPaths 4 (PWPack (PWRecStep 0 4)) = PWTails := congrArg (PWPaths 4) hstep
  exact (Nat.card_congr (Equiv.subtypeEquivRight (reply_valid 4))).trans
    ((path_count pack 4 _ (step_bound hz 4)).trans
      ((congrArg List.length (heq.trans replies.1.symm)).trans replies.2))

-- Shift all readers and all holders together. Safety and quiet
-- membership refer to every reader, so they are unchanged by relabelling.
private lemma dist_sub : ∀ e i : PWReader 7, PWDist e i = (i - e).val := by
  decide +kernel

private lemma rotated (p : Equiv.Perm (PWReader 7))
    (hp : ∀ e i, PWDist (p e) (p i) = PWDist e i)
    (f : PWReader 7) (u : List (PWReader 7)) :
    reply f u ↔ reply (p f) (u.map p) := by
  let rel (x y : PWRecState) := ∀ i, y (p i) = x i
  have bound {x y} (h : rel x y) (c : ℕ) : (∀ i, x i ≤ c) ↔ (∀ i, y i ≤ c) := by
    constructor
    · intro hx j
      obtain ⟨i, rfl⟩ := p.surjective j
      exact (h i).symm ▸ hx i
    · intro hy i
      rw [← h i]
      exact hy _
  have step {x y} (h : rel x y) (e : PWReader 7) :
      rel (PWRecStep x e) (PWRecStep y (p e)) := by
    intro i
    simp only [PWRecStep, hp, h i]
  have end_state (n : ℕ) {x y} (h : rel x y) : target n x ↔ target n y := by
    induction n generalizing x y with
    | zero => exact bound h 4
    | succ n ih =>
      rw [target_succ]
      constructor
      · rintro ⟨hx, e, he⟩
        exact ⟨(bound h 4).mp hx, p e, (ih (step h e)).mp he⟩
      · rintro ⟨hy, j, hj⟩
        obtain ⟨e, rfl⟩ := p.surjective j
        exact ⟨(bound h 4).mpr hy, e, (ih (step h e)).mpr hj⟩
  have word (v : List (PWReader 7)) {x y} (h : rel x y) :
      (PWRecSafe x v 6 ∧ target 5 (v.foldl PWRecStep x)) ↔
      (PWRecSafe y (v.map p) 6 ∧ target 5 ((v.map p).foldl PWRecStep y)) := by
    induction v generalizing x y with
    | nil => exact and_congr (bound h 6) (end_state 5 h)
    | cons e v ih =>
      rw [List.map_cons, PWRecSafe, PWRecSafe, List.foldl_cons, List.foldl_cons,
        and_assoc, and_assoc]
      exact and_congr (bound h 6) (ih (step h e))
  unfold reply
  rw [List.length_map]
  exact and_congr Iff.rfl (word (f :: u) (x := 0) (y := 0) (fun _ => rfl))

/-- Identify the semantic continuations with the distinct paths at
holder four, then transport that count along any cyclic translation. -/
theorem S_all_replies_v1 (pack : T_pack_proof) (replies : T_replies) : T_all_replies := by
  intro f
  let p := Equiv.addRight ((4 : PWReader 7) - f)
  have hp : ∀ e i, PWDist (p e) (p i) = PWDist e i := by
    intro e i
    rw [dist_sub, dist_sub]
    change (i + (4 - f) - (e + (4 - f))).val = (i - e).val
    rw [add_sub_add_right_eq_sub]
  have hf : p f = 4 := by
    change f + (4 - f) = 4
    rw [add_comm, sub_add_cancel]
  have he : {u // reply f u} ≃ {u // reply (p f) u} :=
    Equiv.subtypeEquiv (Equiv.listEquivOfEquiv p) (rotated p hp f)
  rw [hf] at he
  exact (Nat.card_congr he).trans (count_at_four pack replies)

end ProtectiveWithdrawal.Cards
