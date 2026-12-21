module

public import ProtectiveWithdrawal.Cards.Theorems.T_quiet_boxes
import Mathlib.Algebra.Group.Fin.Basic
import Lean.Elab.Tactic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private def digit (b i : Nat) := (b >>> (5*i)) &&& 31
private def rest (e i : Nat) := (i+15-e)%15%2
private def cap (b e i : Nat) :=
  min 4 (if rest e i = 1 then digit b i + 3 else digit b i - 2)
private def cost (z e i : Nat) :=
  if rest e i = 1 then z - 3 else z + 2
private def readers := List.range 15
private def ix (n : Nat) : PWReader 7 := ⟨n%15, Nat.mod_lt n (by decide)⟩

-- For each old representative and each possible holder, either record
-- an impossible work coordinate, or point to a rotated new box covering
-- the entire (coordinatewise) inverse image.
private def covers (ys : List Nat) (b e w : Nat) : Bool :=
  if w < 15 then decide (rest e w ≠ 1 ∧ digit b w < 2)
  else ys.contains (w/15) && readers.all fun i =>
    decide (cap b e i ≤ digit (w/15) ((i+w%15)%15))

-- In the reverse direction the upper corner of each new representative
-- has an actual move into one rotated old box.
private def moves (xs : List Nat) (b w : Nat) : Bool :=
  xs.contains (w/225) && readers.all fun i =>
    decide (digit b i ≤ 4 ∧
      cost (digit b i) (w%15) i ≤ digit (w/225) ((i+w/15%15)%15))

private abbrev Witness := List (Nat × Nat) × List (Nat × Nat)

private def entry (v e : Nat) := (v >>> (80*e)) &&& ((1 <<< 80)-1)

private def verify (xs ys : List Nat) (data : Witness) : Bool :=
  (data.1.map Prod.fst == xs) && (data.2.map Prod.fst == ys) &&
    (data.1.all fun p => readers.all fun e => covers ys p.1 e (entry p.2 e)) &&
    (data.2.all fun p => moves xs p.1 p.2)

-- Untrusted data generation. Each of the 15 entries occupies 80 bits.
private def searchCover (ys : List Nat) (b e : Nat) : Nat := Id.run do
  for i in readers do
    if rest e i != 1 && digit b i < 2 then return i
  for y in ys do
    for r in readers do
      if readers.all (fun i => cap b e i ≤ digit y ((i+r)%15)) then return y*15+r
  return 0

private def searchMove (xs : List Nat) (b : Nat) : Nat := Id.run do
  for e in readers do
    for x in xs do
      for r in readers do
        if readers.all (fun i => cost (digit b i) e i ≤ digit x ((i+r)%15)) then
          return x*225+r*15+e
  return 0

private def generate (xs ys : List Nat) : Witness :=
  (xs.map (fun b => (b, readers.foldr (fun e v => searchCover ys b e + (v <<< 80)) 0)),
   ys.map (fun b => (b, searchMove xs b)))

private def region (xs : List Nat) (x : PWRecState) : Prop :=
  ∃ b ∈ xs, ∃ r : PWReader 7, ∀ i, x i ≤ digit b (i+r).val

private def base (x : PWRecState) : Prop := ∀ i, x i ≤ 4
private def quiet (S : PWRecState → Prop) (x : PWRecState) : Prop :=
  base x ∧ ∃ e, S (PWRecStep x e)

private lemma range_mem (i : PWReader 7) : i.val ∈ readers := List.mem_range.mpr i.isLt

private lemma rotate (e i r : PWReader 7) :
    PWDist e i % 2 = rest (e+r).val (i+r).val := by
  unfold PWDist rest
  change (if e.val ≤ i.val then i.val - e.val else i.val + 15 - e.val) % 2 =
    ((i.val+r.val)%15+15-(e.val+r.val)%15)%15%2
  split <;> omega

private lemma forward {ys : List Nat} {b w : Nat} {e r : PWReader 7}
    {x : PWRecState} (hx : base x)
    (hb : ∀ i, PWRecStep x e i ≤ digit b (i+r).val)
    (hw : covers ys b (e+r).val w = true) : region ys x := by
  unfold covers at hw
  split at hw
  · rename_i h
    let j : PWReader 7 := ⟨w, h⟩
    have hj := hb (j-r)
    rw [PWRecStep, rotate e (j-r) r, sub_add_cancel, ite_eq_right (of_decide_eq_true hw).1] at hj
    have hu : digit b j.val < 2 := (of_decide_eq_true hw).2
    omega
  · obtain ⟨hm, hc⟩ := Bool.and_eq_true_iff.mp hw
    refine ⟨w/15, by simpa using hm, r + ix w, fun i => ?_⟩
    have hi := hb i
    rw [PWRecStep, rotate e i r] at hi
    have hc' := of_decide_eq_true (List.all_eq_true.mp hc _ (range_mem (i+r)))
    rw [← add_assoc]
    refine le_trans ?_ hc'
    have hm' := hx i
    unfold cap
    split <;> split at hi <;> omega

private lemma backward {xs : List Nat} {b w : Nat} {r : PWReader 7}
    {x : PWRecState} (hb : ∀ i, x i ≤ digit b (i+r).val)
    (hw : moves xs b w = true) : quiet (region xs) x := by
  obtain ⟨hm, hc⟩ := Bool.and_eq_true_iff.mp hw
  have bounds (i : PWReader 7) :=
    of_decide_eq_true (List.all_eq_true.mp hc _ (range_mem (i+r)))
  refine ⟨fun i => (hb i).trans (bounds i).1, ix w - r,
    w/225, by simpa using hm, r + ix (w/15), fun i => ?_⟩
  rw [PWRecStep, rotate (ix w - r) i r, sub_add_cancel, ← add_assoc]
  refine le_trans ?_ (bounds i).2
  have hi := hb i
  unfold cost
  change (if rest (w%15) (i+r).val = 1 then x i - 3 else x i + 2) ≤ _
  split <;> omega

private lemma step {xs ys : List Nat} (data : Witness)
    (ok : verify xs ys data = true) : quiet (region xs) = region ys := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨ha, hb⟩, hfor⟩, hback⟩ := ok
  funext x
  apply propext
  constructor
  · rintro ⟨hx, e, b, hm, r, hi⟩
    rw [← ha] at hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact forward hx hi (List.all_eq_true.mp (List.all_eq_true.mp hfor p hp) _ (range_mem (e+r)))
  · rintro ⟨b, hm, r, hi⟩
    rw [← hb] at hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact backward hi (List.all_eq_true.mp hback p hp)

private def stage0 : List Nat :=
    [4874700885542859575428]

private def stage1 : List Nat :=
    [2439658539781630005316]

private def stage2 : List Nat :=
    [78475298346807398468, 150026305663014144130]

private def stage3 : List Nat :=
    [77250248810631794692, 78474102009369726980, 78475297178509119492, 78475298345666482180,
     78475298346806284292, 78475298346807397380, 78475298346807398467, 112990815453444050948,
     113132678841706221572, 113132817380171321348, 113132817515462791172,
     113132817515594911748, 113132817515595040772, 113132817515595040898]

private def stage4 : List Nat :=
    [40356760663212691460, 40427692357343776772, 40427761626576326660, 40427761694222061572,
     40427761694288121860, 40427761694288186372, 40427761694288186435, 78438073212350763012,
     78438142481583312900, 78438142549229047812, 78438142549295108100, 78438142549295172612,
     78438142549295172675, 78475261994137030660, 78475262061782765572, 78475262061848825860,
     78475262061848890372, 78475262061848890435, 78475298311306743812, 78475298311372804100,
     78475298311372868612, 78475298311372868675, 78475298346772729860, 78475298346772794372,
     78475298346772794435, 78475298346807364612, 78475298346807364675, 78475298346807398435,
     111837893948837203972, 111979757337099374596, 111979895875564474372,
     111979896010855944196, 111979896010988064772, 111979896010988193796,
     111979896010988193922, 113095524144780414980, 113095662683245514756,
     113095662818536984580, 113095662818669105156, 113095662818669234180,
     113095662818669234306, 113096752299268640772, 113096752434560110596,
     113096752434692231172, 113096752434692360196, 113096752434692360322,
     113096753498638258180, 113096753498770378756, 113096753498770507780,
     113096753498770507906, 113096753499809517572, 113096753499809646596,
     113096753499809646722, 113096753499810661380, 113096753499810661506,
     113096753499810662497]

private def stage5 : List Nat :=
    [78438073212350763012, 78438142481583312900, 78438142549229047812, 78438142549295108100,
     78438142549295172612, 78438142549295172675, 78475261994137030660, 78475262061782765572,
     78475262061848825860, 78475262061848890372, 78475262061848890435, 78475298311306743812,
     78475298311372804100, 78475298311372868612, 78475298311372868675, 78475298346772729860,
     78475298346772794372, 78475298346772794435, 78475298346807364612, 78475298346807364675,
     78475298346807398435, 111979757337099374596, 111979895875564474372, 111979896010855944196,
     111979896010988064772, 111979896010988193796, 111979896010988193922,
     113095662683245514756, 113095662818536984580, 113095662818669105156,
     113095662818669234180, 113095662818669234306, 113096752434560110596,
     113096752434692231172, 113096752434692360196, 113096752434692360322,
     113096753498770378756, 113096753498770507780, 113096753498770507906,
     113096753499809646596, 113096753499809646722, 113096753499810661506]

private lemma initial : base = region stage0 := by
  have hd : ∀ i : PWReader 7, digit 4874700885542859575428 i.val = 4 := by decide +kernel
  funext x
  apply propext
  constructor
  · intro hx
    refine ⟨4874700885542859575428, by simp [stage0], 0, fun i => ?_⟩
    rw [hd (i+0)]
    exact hx i
  · rintro ⟨b, hb, r, h⟩ i
    simp only [stage0, List.mem_singleton] at hb
    subst b
    exact (h i).trans_eq (hd (i+r))

private def spin (b r : Nat) :=
  (b >>> (5*r)) ||| ((b &&& ((1 <<< (5*r))-1)) <<< (5*(15-r)))

private def layout (xs : List Nat) : Bool :=
  xs.all fun b => readers.all fun r => readers.all fun i =>
    digit (spin b r) i == digit b ((i+r)%15)

private lemma unpack {xs : List Nat} (ok : layout xs = true) (x : PWRecState) :
    region xs x ↔ ∃ b ∈ xs.flatMap (fun a => readers.map (spin a)),
      ∀ i, x i ≤ digit b i.val := by
  have hd {b : Nat} (hb : b ∈ xs) (r i : PWReader 7) :
      digit (spin b r.val) i.val = digit b (i+r).val := by
    have h := List.all_eq_true.mp ok b hb
    exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h _ (range_mem r)) _ (range_mem i))
  constructor
  · rintro ⟨b, hb, r, hi⟩
    refine ⟨spin b r.val, List.mem_flatMap.mpr ⟨b, hb,
      List.mem_map.mpr ⟨r.val, range_mem r, rfl⟩⟩, fun i => ?_⟩
    exact (hi i).trans_eq (hd hb r i).symm
  · rintro ⟨a, ha, hi⟩
    obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    let t : PWReader 7 := ⟨r, List.mem_range.mp hr⟩
    exact ⟨b, hb, t, fun i => (hi i).trans_eq (hd hb t i)⟩

set_option maxHeartbeats 8000000 in
private lemma bits : layout stage5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private def w01 : Witness := by
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr (generate stage0 stage1))

set_option maxHeartbeats 8000000 in
private lemma step01 : quiet (region stage0) = region stage1 :=
  step w01 (by decide +kernel)

set_option maxHeartbeats 8000000 in
private def w12 : Witness := by
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr (generate stage1 stage2))

set_option maxHeartbeats 8000000 in
private lemma step12 : quiet (region stage1) = region stage2 :=
  step w12 (by decide +kernel)

set_option maxHeartbeats 8000000 in
private def w23 : Witness := by
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr (generate stage2 stage3))

set_option maxHeartbeats 8000000 in
private lemma step23 : quiet (region stage2) = region stage3 :=
  step w23 (by decide +kernel)

set_option maxHeartbeats 8000000 in
private def w34 : Witness := by
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr (generate stage3 stage4))

set_option maxHeartbeats 8000000 in
private lemma step34 : quiet (region stage3) = region stage4 :=
  step w34 (by decide +kernel)

set_option maxHeartbeats 8000000 in
private def w45 : Witness := by
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr (generate stage4 stage5))

set_option maxHeartbeats 8000000 in
private lemma step45 : quiet (region stage4) = region stage5 :=
  step w45 (by decide +kernel)

set_option maxHeartbeats 8000000 in
private def w55 : Witness := by
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr (generate stage5 stage5))

set_option maxHeartbeats 8000000 in
private lemma step55 : quiet (region stage5) = region stage5 :=
  step w55 (by decide +kernel)

-- Both the root and each transition are equalities of predicates on
-- unrestricted natural-valued states. The bound four is part of quiet.
theorem S_quiet_boxes_v1 : T_quiet_boxes := by
  have h5 : quiet^[5] base = region stage5 := by
    change quiet (quiet (quiet (quiet (quiet base)))) = _
    rw [initial, step01, step12, step23, step34, step45]
  have h6 : quiet^[6] base = region stage5 := by
    rw [Function.iterate_succ_apply' quiet 5, h5, step55]
  intro x
  let B := ∃ b ∈ PWQuietBoxes, ∀ i, x i ≤ digit b i.val
  change ((quiet^[5] base) x ↔ B) ∧ ((quiet^[6] base) x ↔ B)
  rw [h5, h6]
  exact ⟨unpack bits x, unpack bits x⟩

end ProtectiveWithdrawal.Cards
