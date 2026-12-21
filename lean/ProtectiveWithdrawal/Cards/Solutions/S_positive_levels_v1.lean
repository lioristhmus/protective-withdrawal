module

public import ProtectiveWithdrawal.Cards.Theorems.T_positive_levels
public import ProtectiveWithdrawal.Cards.Theorems.T_replies
public meta import ProtectiveWithdrawal.Cards.Theorems.T_positive_levels
public meta import ProtectiveWithdrawal.Cards.Theorems.T_replies
import Lean

@[expose] public section

namespace ProtectiveWithdrawal.Cards

set_option Elab.async false

-- Generate candidate witnesses privately at elaboration time.

private def code (w : Nat → Nat) : Nat :=
  (List.range 15).foldl (fun a i => a + (w i <<< (5*i))) 0

private def ones := code fun _ => 1
private def tops := 16 * ones
private def mask (e : Nat) : Nat := code fun i => (i+15-e)%15%2
private def bumps := (List.range 15).map fun e => 18 * ones - 5 * mask e
private def step (x b : Nat) : Nat :=
  let v := x+b
  v &&& (15*((v >>> 4) &&& ones))

private def within (x c : Nat) : Bool := ((x+(15-c)*ones) &&& tops) == 0
private def clears (x y : Nat) : Bool := ((x+tops-y) &&& tops) == tops
private def quiet (x : Nat) : List Nat :=
  bumps.filterMap fun b => let y := step x b; if within y 4 then some y else none

private def hiMask (x y : Nat) : Nat :=
  15 * (((x + tops - y) >>> 4) &&& ones)
private def larger (x y : Nat) : Nat :=
  let h := hiMask x y
  y ^^^ ((x ^^^ y) &&& h)
private def smaller (x y : Nat) : Nat :=
  let h := hiMask x y
  x ^^^ ((x ^^^ y) &&& h)
private abbrev Rule := Nat × Nat × Nat

private def trans (bs : List Nat) : Rule :=
  let cap := bs.foldr (fun b c => smaller (6*ones) (c+tops-b)) (4*ones)
  let start := bs.foldl step 0
  let active := 15*(((26*ones-(bs.map (fun b => 18*ones-b)).sum) >>> 4) &&& ones)
  (cap,start,active)

private def useRow (x : Nat) (r : Rule) : Option Nat :=
  if clears r.1 x then some (larger (x &&& r.2.2) r.2.1) else none

private abbrev Cache := Std.HashMap Nat (Nat × Nat × Nat)
private abbrev Acc := StateM Cache
private abbrev Rules := Array (List Rule)

private def init : Cache := Id.run do
  let mut c : Cache := {}
  for i in [:16381] do
    let e := PWBook.1 i
    if e != 0 then c := c.insert (e &&& (2^75-1)) (0,e >>> 78,5)
  return c

private def rules (c : Cache) : Rules := Id.run do
  let rs := PWReplies.map fun w => trans (PWBump 4 :: w)
  let ks := rs.map fun r => (r, (c.getD (PWOrbit r.2.1) (0,100,0)).2.1)
  return ((List.range 12).map fun d => ks.filterMap fun (r,b) => if b > d then some r else none).toArray

private def walk (rs : List Rule) (p : Nat → Acc Bool) (k : Nat) (d : Nat) : Acc Nat := do
  if d < 8 then
    if !(← (quiet k).anyM p) then return 1
  for f in [2,3,4] do
    let q := PWTurn k f
    if !(← rs.anyM fun r => match useRow q r with
                                | some y => p y
                                | none => pure false) then return f
  if d ≥ 8 then
    if !(← (quiet k).anyM p) then return 1
  return 20

private def memoized (bound d : Nat) (test : Nat → Acc Nat) (x : Nat) : Acc Bool := do
  if (← get).size ≥ bound then return true
  let k := PWOrbit x
  let v := (← get).getD k (0,100,0)
  if d+1 ≤ v.1 then return true
  if v.2.1 ≤ d+1 then return false
  let failure ← test k
  if (← get).size ≥ bound then return true
  let cur := (← get).getD k (0,100,0)
  if failure == 20 then
    modify fun c => c.insert k (d+1,cur.2)
    return true
  else
    if cur.2.1 > d+1 then modify fun c => c.insert k (cur.1,d+1,failure)
    return false

private def search (bound : Nat) (m : Rules) : Nat → Nat → Acc Bool
  | 0 => memoized bound 0 (fun k => pure (if PWLive 5 k then 20 else 0))
  | t+1 => memoized bound (t+1) (fun k => walk m[t+1]! (search bound m t) k (t+1))

private abbrev Roots := List (Nat × Nat)
private abbrev Index := Std.HashMap Nat Nat

-- Order the four witnesses as quiet, then the three rotations.
private def actions (c : Cache) (d x : Nat) (rs : List (Nat × Rule)) (f : Nat) :
    Option (Nat × Nat) :=
  let test := fun a y =>
    let z := PWOrbit y
    if (c.getD z (0,100,0)).1 ≥ d then some (a,z) else none
  if f == 1 then bumps.zipIdx.findSome? fun (b,i) =>
    let y := step x b
    if within y 4 then test i y else none
  else rs.findSome? fun (i,r) => do
    let y ← useRow (PWTurn x f) r
    test i y

private def trim (c : Cache) (ps : Roots) : Option (Array Nat × Index) := do
  let rs := PWParts.zipIdx.flatMap fun (ws,i) => ws.zipIdx.map fun (w,j) =>
    (16*j+i, trans (PWBump 4 :: w))
  let mut pw := ps
  let mut seen : Index := {}
  let mut rows := #[]
  for j in [:12] do
    let d := 11-j
    let mut todo := []
    for (r,x) in pw do
      if r < d then
        todo := (r,x) :: todo
        continue
      if seen.contains x then continue
      seen := seen.insert x rows.size
      if (c.getD x (0,100,0)).1 ≤ d then return ← none
      let mut es := []
      if d > 0 then
        for f in [1,2,3,4] do
          let (a,y) ← actions c d x rs f
          es := (a,y) :: es
          todo := (d-1,y) :: todo
      rows := rows.push (x,d,es)
    pw := todo
  let packed := rows.map fun (x,d,es) =>
    let w := es.foldl (fun p (a,y) => (p <<< 24) + (a <<< 12) + seen.getD y 4095) 0
    x + (d <<< 75) + (w <<< 79)
  return (packed,seen)

open Lean in
private def reflectPart (w : Nat) : Nat → Array Nat → Expr
  | 0, xs =>
    let data := xs.foldr (fun x a => x + (a <<< w)) 0
    mkApp2 (mkConst ``PWReadPart) (mkRawNatLit w) (mkRawNatLit data)
  | n+1, xs =>
    let k := xs.size / 2
    mkApp3 (mkConst ``PWEitherPart) (mkRawNatLit k)
      (reflectPart w n (xs.extract 0 k)) (reflectPart w n (xs.extract k xs.size))

private def seedKeys (xs : List (List Nat)) : List Nat :=
  (Std.HashSet.ofList (xs.flatten.map PWOrbit)).toList.mergeSort

open Lean in
private def build (a b : List (List Nat)) : Elab.Tactic.TacticM Unit := do
  let mut c := init
  let m := rules c
  let bound := 112000
  let mut ps := []
  for (d,ks) in [(11,seedKeys a), (10,seedKeys b)] do
    for x in ks do
      let (ok,t) := (search bound m d x).run c
      c := t
      unless ok && c.size < bound do throwError "search failed or exceeded bound"
      ps := (d,x) :: ps
  let some (rows,seen) := trim c ps | throwError "missing witness"
  let ids := (a.flatten ++ b.flatten).toArray.map fun x => seen.getD (PWOrbit x) 4095
  unless rows.size == 3446 do throwError "unexpected number of witnesses"
  let src ← Meta.mkAppM ``Prod.mk #[reflectPart 175 6 rows, reflectPart 12 5 ids]
  (← Elab.Tactic.getMainGoal).assign src

set_option maxHeartbeats 180000000 in
private def cert : PWTable := by
  run_tac build PWPos11 PWPos10

set_option maxHeartbeats 18000
attribute [local irreducible] PWOrbit PWFlip PWTails PWParts PWPlay PWBumps PWLive PWPackedStep PWPackedWithin PWSpin PWLevel

private def key (e : ℕ) := e &&& (2^75-1)
private def depth (e : ℕ) := (e >>> 75) &&& 15
private def edge (e i : ℕ) := (e >>> (79 + 24*i)) &&& (2^24-1)

private def linked (t : PWTable) (d y i : ℕ) : Bool :=
  decide (i < 3446) && key (t.1 i) == PWOrbit y && decide (d ≤ depth (t.1 i))

private def quietOK (t : PWTable) (d x a : ℕ) : Bool :=
  match PWBumps[a >>> 12]? with
  | none => false
  | some b =>
    let y := PWPackedStep x b
    PWPackedWithin y 4 && linked t d y (a &&& 4095)

private def forcedOK (parts : List (List (List ℕ))) (play : List ℕ → Option ℕ) (t : PWTable) (d a : ℕ) : Bool :=
  match parts[(a >>> 12) &&& 15]? with
  | none => false
  | some ws =>
    match ws[a >>> 16]? with
    | none => false
    | some w =>
      match play w with
      | none => false
      | some y => linked t d y (a &&& 4095)

private def rowOK (t : PWTable) (i : ℕ) : Bool :=
  let e := t.1 i
  let x := key e
  let d := depth e - 1
  PWLive 5 x && (depth e == 0 ||
    (quietOK t d x (edge e 0) && forcedOK PWParts (fun w => PWPlay x (PWBump 4 :: w)) t d (edge e 1) &&
      forcedOK PWParts (fun w => PWPlay (PWSpin x) (PWBump 4 :: w)) t d (edge e 2) &&
      forcedOK PWParts (fun w => PWPlay (PWSpin (PWSpin x)) (PWBump 4 :: w)) t d (edge e 3)))

private def batch (t : PWTable) (s : ℕ) : Bool :=
  (List.range 32).all fun i => if s+i < 3446 then rowOK t (s+i) else true


private def Good (t : PWTable) : Prop := ∀ i, i < 3446 → rowOK t i = true

private lemma viaLink {t : PWTable} {j : ℕ}
    (ih : ∀ i, i < 3446 → j ≤ depth (t.1 i) → PWLevel j (key (t.1 i)))
    {d y i : ℕ} (hj : j ≤ d) (h : linked t d y i = true) :
    PWLevel j (PWOrbit y) := by
  simp only [linked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1.2 ▸ ih i h.1.1 (Nat.le_trans hj h.2)

private lemma viaQuiet {t : PWTable} {j : ℕ}
    (ih : ∀ i, i < 3446 → j ≤ depth (t.1 i) → PWLevel j (key (t.1 i)))
    {d x a : ℕ} (hj : j ≤ d) (h : quietOK t d x a = true) :
    ∃ b ∈ PWBumps, PWPackedWithin (PWPackedStep x b) 4 = true ∧
      PWLevel j (PWOrbit (PWPackedStep x b)) := by
  unfold quietOK at h
  split at h
  · exact (Bool.false_ne_true h).elim
  · rename_i b hb
    have hh := Bool.and_eq_true_iff.mp h
    exact ⟨b, List.mem_of_getElem? hb, hh.1, viaLink ih hj hh.2⟩

private lemma viaForced {parts : List (List (List ℕ))} {tails : List (List ℕ)} (hr : parts.flatten = tails) (play : List ℕ → Option ℕ) {t : PWTable} {j : ℕ}
    (ih : ∀ i, i < 3446 → j ≤ depth (t.1 i) → PWLevel j (key (t.1 i)))
    {d a : ℕ} (hj : j ≤ d) (h : forcedOK parts play t d a = true) :
    ∃ w ∈ tails, ∃ y, play w = some y ∧ PWLevel j (PWOrbit y) := by
  unfold forcedOK at h
  split at h
  · exact (Bool.false_ne_true h).elim
  · rename_i ws hs
    split at h
    · exact (Bool.false_ne_true h).elim
    · rename_i w hw
      split at h
      · exact (Bool.false_ne_true h).elim
      · rename_i y hy
        have hm : w ∈ parts.flatten :=
          List.mem_flatten.mpr ⟨ws, List.mem_of_getElem? hs, List.mem_of_getElem? hw⟩
        have hp : w ∈ tails := Eq.mp (congrArg (fun l => w ∈ l) hr) hm
        exact ⟨w, hp, y, hy, viaLink ih hj h⟩

-- Induct on the required depth, allowing repeated visits to an entry
-- whose stored depth exceeds the depth required on that visit.
private lemma sound (hr : T_replies) {t : PWTable} (ht : Good t) (j : ℕ) :
    ∀ i, i < 3446 → j ≤ depth (t.1 i) → PWLevel j (key (t.1 i)) := by
  induction j with
  | zero =>
    intro i hi _
    unfold PWLevel
    exact (Bool.and_eq_true_iff.mp (ht i hi)).1
  | succ j ih =>
    intro i hi hd
    have h := ht i hi
    have hn : depth (t.1 i) ≠ 0 := by omega
    have hj : j ≤ depth (t.1 i) - 1 := by omega
    simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hn, false_or] at h
    unfold PWLevel
    refine ⟨h.1, viaQuiet ih hj h.2.1.1.1, ?_⟩
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact viaForced (parts := PWParts) hr.1 (fun w => PWPlay (key (t.1 i)) (PWBump 4 :: w)) ih hj h.2.1.1.2
    · exact viaForced (parts := PWParts) hr.1 (fun w => PWPlay (PWSpin (key (t.1 i))) (PWBump 4 :: w)) ih hj h.2.1.2
    · exact viaForced (parts := PWParts) hr.1 (fun w => PWPlay (PWSpin (PWSpin (key (t.1 i)))) (PWBump 4 :: w)) ih hj h.2.2

private def indexed {α : Type} (f : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | s, x :: xs => f s x && indexed f (s+1) xs

private lemma indexedAt {α : Type} {f : ℕ → α → Bool} {s : ℕ} {xs : List α}
    (h : indexed f s xs = true) {x : α} (hx : x ∈ xs) : ∃ i, f i x = true := by
  induction xs generalizing s with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a xs ih =>
    rw [indexed, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨s, h.1⟩
    · exact ih h.2 hm

private def covered (t : PWTable) (d start : ℕ) (xs : List (List ℕ)) : Bool :=
  indexed (fun i ys => indexed (fun j y => linked t d y (t.2 (start + 32*i + j))) 0 ys) 0 xs

private lemma viaRoots (hr : T_replies) {t : PWTable} (ht : Good t) {d start : ℕ}
    {xs : List (List ℕ)} (hc : covered t d start xs = true) :
    ∀ b ∈ xs.flatten, PWLevel d (PWOrbit b) := by
  intro b hb
  obtain ⟨ys, hy, hm⟩ := List.mem_flatten.mp hb
  obtain ⟨i, hi⟩ := indexedAt hc hy
  obtain ⟨j, hj⟩ := indexedAt hi hm
  exact viaLink (sound hr ht d) (Nat.le_refl d) hj

private def chunk (t : PWTable) (s n : ℕ) : Prop :=
  ∀ i, s ≤ i → i < s + 32 * 2 ^ n → i < 3446 → rowOK t i = true

private lemma base {t : PWTable} {s : ℕ} (h : batch t s = true) : chunk t s 0 := by
  intro i lo hi hm
  change i < s + 32 at hi
  have hr : i - s ∈ List.range 32 := List.mem_range.mpr (by omega)
  have he := List.all_eq_true.mp h _ hr
  rw [Nat.add_sub_of_le lo, ite_eq_left hm] at he
  exact he

private lemma join {t : PWTable} {s n : ℕ}
    (a : chunk t s n) (b : chunk t (s + 32 * 2 ^ n) n) :
    chunk t s (n + 1) := by
  intro i lo hi
  by_cases h : i < s + 32 * 2 ^ n
  · exact a i lo h
  · rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two, ← Nat.add_assoc] at hi
    exact b i (Nat.le_of_not_gt h) hi

set_option maxHeartbeats 30000000

private theorem roots11 : covered cert 11 0 PWPos11 = true := by decide +kernel

-- Split along block boundaries. The shift is used only to find the
-- witness. Each lookup still checks the entire key and required depth.
private def coverage (t : PWTable) (d : ℕ) : ℕ → ℕ → List (List ℕ) → Prop
  | 0, s, xs => covered t d s xs = true
  | n+1, s, xs =>
    coverage t d n s (xs.take (4 * 2^n)) ∧
    coverage t d n (s + 32 * (4 * 2^n)) (xs.drop (4 * 2^n))

private lemma coveredLevels (hr : T_replies) {t : PWTable} (ht : Good t)
    {d n s : ℕ} {xs : List (List ℕ)} (hc : coverage t d n s xs) :
    ∀ b ∈ xs.flatten, PWLevel d (PWOrbit b) := by
  induction n generalizing s xs with
  | zero => exact viaRoots hr ht (start := s) hc
  | succ n ih =>
    rw [coverage] at hc
    intro b hb
    obtain ⟨ys, hy, hm⟩ := List.mem_flatten.mp hb
    rw [← List.take_append_drop (4 * 2^n) xs, List.mem_append] at hy
    rcases hy with h | h
    · exact ih hc.1 b (List.mem_flatten.mpr ⟨ys, h, hm⟩)
    · exact ih hc.2 b (List.mem_flatten.mpr ⟨ys, h, hm⟩)

private theorem roots10 : coverage cert 10 4 54 PWPos10 := by
  iterate 4 (all_goals (rw [coverage]; constructor))
  all_goals (rw [coverage]; decide +kernel)

private theorem part0 : chunk cert 0 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part128 : chunk cert 128 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part256 : chunk cert 256 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part384 : chunk cert 384 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part512 : chunk cert 512 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part640 : chunk cert 640 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part768 : chunk cert 768 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part896 : chunk cert 896 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part1024 : chunk cert 1024 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part1152 : chunk cert 1152 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part1280 : chunk cert 1280 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part1408 : chunk cert 1408 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part1536 : chunk cert 1536 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part1664 : chunk cert 1664 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part1792 : chunk cert 1792 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part1920 : chunk cert 1920 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part2048 : chunk cert 2048 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part2176 : chunk cert 2176 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part2304 : chunk cert 2304 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part2432 : chunk cert 2432 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part2560 : chunk cert 2560 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part2688 : chunk cert 2688 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part2816 : chunk cert 2816 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part2944 : chunk cert 2944 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part3072 : chunk cert 3072 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part3200 : chunk cert 3200 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

private theorem part3328 : chunk cert 3328 2 := by
  iterate 2 (all_goals apply join)
  all_goals (apply base; decide +kernel)

/-- Replay all witnesses in the kernel, then use induction on the
requested number of steps from each given success bound. -/
theorem S_positive_levels_v1 (hr : T_replies) : T_positive_levels := by
  have h : chunk cert 0 7 := by
    iterate 5 (all_goals apply join)
    · exact part0
    · exact part128
    · exact part256
    · exact part384
    · exact part512
    · exact part640
    · exact part768
    · exact part896
    · exact part1024
    · exact part1152
    · exact part1280
    · exact part1408
    · exact part1536
    · exact part1664
    · exact part1792
    · exact part1920
    · exact part2048
    · exact part2176
    · exact part2304
    · exact part2432
    · exact part2560
    · exact part2688
    · exact part2816
    · exact part2944
    · exact part3072
    · exact part3200
    · exact part3328
    all_goals (intro i lo hi hm; omega)
  have ht : Good cert := fun i hi => h i (Nat.zero_le i) (Nat.lt_trans hi (by decide)) hi
  exact ⟨viaRoots hr ht roots11, coveredLevels hr ht roots10⟩

end ProtectiveWithdrawal.Cards
