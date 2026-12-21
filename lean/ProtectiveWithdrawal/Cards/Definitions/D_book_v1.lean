module

public import Mathlib.Data.Nat.Notation
import Lean

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/- Generate candidate data for Appendix A.3. The search is used only at
elaboration time. All checks on the resulting values are separate. -/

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

private def viable : Nat → Nat → Bool
  | 0, _ => true
  | t+1, x => (quiet x).any (viable t)

private def norm (x : Nat) : Nat :=
  let r := code fun i => (x >>> (5*((17-i)%15))) &&& 31
  let shift := fun z k => ((z <<< (5*k)) &&& (2^75-1)) ||| (z >>> (5*(15-k)))
  min (min x (min (shift x 5) (shift x 10))) (min r (min (shift r 5) (shift r 10)))

private def options : Nat → Nat → List (List Nat)
  | 0, x => if within x 4 && viable 5 x then [[]] else []
  | t+1, x => bumps.flatMap fun b =>
    let y := step x b
    if within y 6 then (options t y).map (fun v => b :: v) else []

private def rows (e : Nat) : List (List Nat) :=
  let b := 18*ones-5*mask e
  (options 4 (step 0 b)).map (fun v => b :: v)

private def keep (xs : List Nat) : List Nat := (Std.HashSet.ofList xs).toList

-- Compress each five-step word into a capacity, an endpoint from zero
-- and a mask of the coordinates that can retain their starting load.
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

private def qs : List Nat := [4,9,14]
private def modes : List (List Rule) := qs.map fun e => (rows e).map trans

-- Each cache entry stores two depth bounds and a candidate failing action.
private abbrev Cache := Std.HashMap Nat (Nat × Nat × Nat)
private abbrev Acc := StateM Cache

private def memoized (bound d : Nat) (test : Nat → Acc Nat) (x : Nat) : Acc Bool := do
  if (← get).size ≥ bound then return true
  let k := norm x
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
    modify fun c => c.insert k (cur.1,d+1,failure)
    return false

private def checkRows (p : Nat → Acc Bool) (x : Nat) (m : List Rule) : Acc Bool :=
  m.anyM fun r => match useRow x r with
                    | some y => p y
                    | none => pure false

private def hurdles (m : List (List Rule)) (p : Nat → Acc Bool) (k : Nat) : Acc Nat := do
  if !(← (quiet k).anyM p) then return 1
  for (bs,f) in m.zip qs do
    if !(← checkRows p k bs) then return f
  return 20

private def search (bound : Nat) (m : List (List Rule)) : Nat → Nat → Acc Bool
  | 0 => memoized bound 0 (fun k => pure (if viable 5 k then 20 else 0))
  | t+1 => memoized bound (t+1) (hurdles m (search bound m t))

private def links (m : List (List Rule)) (x f : Nat) : List Nat :=
  if f == 0 then []
  else if f == 1 then quiet x
  else (m[((f-4)/5)]?.getD []).filterMap (useRow x)

private def needed (m : List (List Rule)) (c : Cache) (roots : List Nat) : List Nat := Id.run do
  let mut ns := roots
  let mut seen := Std.HashSet.ofList ns
  for _ in [:20] do
    let mut ls := []
    for x in ns do
      for y in links m x (c.getD x (0,100,0)).2.2 do
        let u := norm y
        if !(seen.contains u) then
          ls := u :: ls
          seen := seen.insert u
    ns := ls
    if ns.isEmpty then break
  return seen.toList

-- Reserve the low 75 bits for the state and the next three for the action.
private def encode (c : Cache) (x : Nat) : Nat :=
  let v := c.getD x (0,100,0)
  let act := v.2.2
  x + (((if act == 0 then 0 else if act == 1 then 1 else act / 5 + 2) + 8 * v.2.1) <<< 75)

private def labels (m : List (List Rule)) : List Nat × Cache := Id.run do
  let roots := keep ((links m 0 4).map norm)
  let mut c : Cache := {}
  let mut ns := roots
  for d in [1:13] do
    let (xs',cache) := (ns.filterM (search 110000 m d)).run c
    c := cache
    ns := xs'
    if ns.isEmpty || c.size ≥ 110000 then break
  if !ns.isEmpty then return ([],c)
  let xs := 0 :: needed m c roots
  return (xs,c.insert 0 (0,18,4))

-- Group keys by bin, then search for displacements in decreasing bin size.
private def numBins := 8191
private def numSlots := 16381
private def bin (x : Nat) := (x ^^^ (x >>> 1)) % numBins
private def slot (x d : Nat) := (x + d) % numSlots

private def table (xs : List Nat) (c : Cache) : Array Nat × Array Nat × Nat := Id.run do
  let mut groups := Array.replicate numBins ([] : List Nat)
  for x in xs do
    groups := groups.modify (bin x) (x :: ·)
  let order := (List.range numBins).mergeSort fun a b =>
    (groups[a]?.getD []).length ≥ (groups[b]?.getD []).length
  let mut vs := Array.replicate numSlots 0
  let mut ds := Array.replicate numBins 0
  let mut mx := 0
  for i in order do
    let group := groups[i]?.getD []
    let mut done := false
    for d in [:4096] do
      if group.all (fun x => vs[slot x d]?.getD 1 == 0) then
        ds := ds.set! i d
        mx := max mx d
        for x in group do
          vs := vs.set! (slot x d) (encode c x)
        done := true
        break
    if !done then return (#[],#[],i)
  return (vs,ds,mx)

/-- Read field i of width w in a block, least significant field first. -/
def PWReadPart (w src i : ℕ) : ℕ := (src >>> (w*i)) &&& (2^w-1)

/-- Join two block readers with the right block starting at index k. -/
def PWEitherPart (k : ℕ) (l r : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < k then l i else r (i-k)

open Lean in
private def reflectPart (w : Nat) : Nat → Array Nat → Expr
  | 0, xs =>
    let data := xs.foldr (fun x a => x + (a <<< w)) 0
    mkApp2 (mkConst ``PWReadPart) (mkRawNatLit w) (mkRawNatLit data)
  | n+1, xs =>
    let k := xs.size / 2
    mkApp3 (mkConst ``PWEitherPart) (mkRawNatLit k)
      (reflectPart w n (xs.extract 0 k)) (reflectPart w n (xs.extract k xs.size))

-- Resolve the search code privately. The terms it emits reference only
-- the public block readers, numeric literals and standard constructors.
local elab "generate_book_data " t:tactic : tactic =>
  Lean.withoutExporting (Lean.Elab.Tactic.evalTactic t)

set_option maxHeartbeats 130000000 in
/-- Candidate rank table and bin displacements for the A.3 closure test. -/
def PWBook : (ℕ → ℕ) × (ℕ → ℕ) := by
  generate_book_data run_tac
    let (xs,c) := labels modes
    let (vs,ds,mx) := table xs c
    if xs.isEmpty || mx ≥ 4096 || vs.size != numSlots then throwError "candidate table generation failed"
    let src ← Lean.Meta.mkAppM ``Prod.mk #[reflectPart 84 8 vs,reflectPart 12 5 ds]
    (← Lean.Elab.Tactic.getMainGoal).assign src

set_option maxHeartbeats 10000000 in
/-- Candidate four-step replies after forcing holder four at zero, grouped
by the first free holder in order from zero to fourteen. -/
def PWParts : List (List (List ℕ)) := by
  generate_book_data run_tac
    let b4 := 18*ones-5*mask 4
    let y := step 0 b4
    let ls := bumps.map fun b => (options 3 (step y b)).map (b :: ·)
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr ls)

/-- Concatenate the candidate replies in holder order. -/
def PWReplies : List (List ℕ) := PWParts.flatten

end ProtectiveWithdrawal.Cards
