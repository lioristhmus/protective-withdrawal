module

public import ProtectiveWithdrawal.Cards.Definitions.D_book_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_barrier_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_frontier_v1
public meta import ProtectiveWithdrawal.Cards.Definitions.D_book_v1
public meta import ProtectiveWithdrawal.Cards.Definitions.D_barrier_v1
public meta import ProtectiveWithdrawal.Cards.Definitions.D_frontier_v1
import Lean

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/- Appendix A.3. The search and dominance filter are only used to generate
candidate numbers. The table includes links for the full reply lists. -/

private def quiet (x : Nat) : List Nat :=
  PWBumps.filterMap fun b =>
    let y := PWPackedStep x b
    if PWPackedWithin y 4 then some y else none

-- Compress a forced word for the search, with the same rules as in the book.
private def hiMask (x y : Nat) : Nat :=
  15 * (((x + PWTop - y) >>> 4) &&& PWOnes)
private def larger (x y : Nat) : Nat :=
  let h := hiMask x y
  y ^^^ ((x ^^^ y) &&& h)
private def smaller (x y : Nat) : Nat :=
  let h := hiMask x y
  x ^^^ ((x ^^^ y) &&& h)
private abbrev Rule := Nat × Nat × Nat

private def trans (bs : List Nat) : Rule :=
  let cap := bs.foldr (fun b c => smaller (6*PWOnes) (c+PWTop-b)) (4*PWOnes)
  let start := bs.foldl PWPackedStep 0
  let active := 15*(((26*PWOnes-(bs.map (fun b => 18*PWOnes-b)).sum) >>> 4) &&& PWOnes)
  (cap,start,active)

private def useRow (x : Nat) (r : Rule) : Option Nat :=
  if PWPackedGE r.1 x then some (larger (x &&& r.2.2) r.2.1) else none

private abbrev Cache := Std.HashMap Nat (Nat × Nat × Nat)
private abbrev Acc := StateM Cache
private abbrev Rules := Array (List Rule)

private def init (book : Array Nat) : Cache := Id.run do
  let mut c : Cache := {}
  for e in book do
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

private def edges (m : Rules) (d x f : Nat) : List Nat :=
  if f == 1 then quiet x
  else m[d]!.filterMap (useRow (PWTurn x f))

private abbrev Keys := Std.HashSet Nat

-- In each digit position i, masks for cutoffs 0 through 3 select
-- exactly those slots whose i-th digit is at most the cutoff.
private def insertMasks (ms : Array Nat) (x k : Nat) : Array Nat := Id.run do
  let mut ms := ms
  for i in [:15] do
    let d := (x >>> (5*i)) &&& 31
    for j in [d:4] do
      ms := ms.modify (5*i+j) (· ||| k)
  return ms

private def witness (ms : Array Nat) (eligible x : Nat) : Option Nat := Id.run do
  let mut g := 0
  for y in [x,PWFlip x] do
    for z in [y,PWSpin y,PWSpin (PWSpin y)] do
      let mut t := eligible
      for i in [:15] do
        let d := (z >>> (5*i)) &&& 31
        if d < 4 then t := t &&& ms[5*i+d]!
        if t == 0 then break
      if t != 0 then return some (Nat.log2 (t ^^^ (t-1)) + (g <<< 15))
      g := g+1
  return none

private def key (e : Nat) := e &&& (2^75-1)
private def act (e : Nat) := (e >>> 75) &&& 7

-- Bits 0..16380 encode book slots. Bits 16384+i encode new rows.
-- A book rank is one more than its associated exclusion depth.
private def addSlots (ms ds es : Array Nat) (book : Bool) : Array Nat × Array Nat := Id.run do
  let mut ms := ms
  let mut ds := ds
  for i in [:es.size] do
    let e := es[i]!
    if e == 0 then continue
    let k := 1 <<< (if book then i else 16384+i)
    ms := insertMasks ms (key e) k
    let d := (e >>> 78) - (if book then 1 else 0)
    for j in [d:12] do
      ds := ds.modify j (· ||| k)
  return (ms,ds)

private def reps (xs : List Nat) : List Nat :=
  (Std.HashSet.ofList (xs.map PWOrbit)).toList.mergeSort

-- Process requests from deeper to shallower. At fixed depth a smaller
-- orbit representative may already settle a request by domination.
private def reduceRows (m : Rules) (c : Cache) (ms ds : Array Nat)
    (n11 n10 : List Nat) : Option (Array Nat) := do
  let mut xs : Keys := {}
  let mut rows := #[]
  for j in [:12] do
    let d := 11-j
    for x in (if d == 11 then n11 else if d == 10 then n10 else []) do
      xs := xs.insert x
    let mut small := Array.replicate 75 0
    let mut k := 1
    let mut out : Keys := {}
    for x in xs.toList.mergeSort do
      let (_,b,f) := c.getD x (0,100,0)
      if b > d+1 || b == 0 then return ← none
      if f == 5 || (witness ms ds[d]! x).isSome || (witness small (k-1) x).isSome then continue
      if rows.size ≥ 4096 then return ← none
      small := insertMasks small x k
      k := k*2
      let a := if f == 0 || !PWLive 5 x then 0 else f
      rows := rows.push (x + (a <<< 75) + (d <<< 78))
      if a == 0 then continue
      if d == 0 then return ← none
      for y in edges m d x a do
        out := out.insert (PWOrbit y)
      if out.size > 45000 then return ← none
    xs := out
  return rows.qsort (fun a b => act a < act b || (act a == act b && a < b))

-- Replay actual moves in their original order, including those skipped
-- during search. An invalid move gets a placeholder field.
private def linkRow (ms ds : Array Nat) (e : Nat) : Option Nat := do
  let a := act e
  if a == 0 then return 0
  let x := key e
  let r := ds[(e >>> 78)-1]!
  let ys := if a == 1 then PWBumps.map fun b =>
      let y := PWPackedStep x b
      if PWPackedWithin y 4 then some y else none
    else PWReplies.map fun w => PWPlay (PWTurn x a) (PWBump 4 :: w)
  let mut t := 0
  for y in ys.reverse do
    let u ← match y with
      | none => some 0
      | some z => witness ms r z
    t := (t <<< 18) + u
  return t

-- Bound each block by both row count and total field width.
open Lean in
private def reflectRows : Nat → Array Nat → Expr
  | 0, xs =>
    let w := xs.foldl (fun a x => max a (x.log2+1)) 1
    let data := xs.foldr (fun x a => x + (a <<< w)) 0
    mkApp2 (mkConst ``PWReadPart) (mkRawNatLit w) (mkRawNatLit data)
  | n+1, xs =>
    if xs.size ≤ 128 && xs.all (fun x => (x.log2+1)*xs.size ≤ 12288) then reflectRows 0 xs
    else
      let k := xs.size/2
      mkApp3 (mkConst ``PWEitherPart) (mkRawNatLit k)
        (reflectRows n (xs.extract 0 k)) (reflectRows n (xs.extract k xs.size))

local elab "generate_negative_data " t:tactic : tactic =>
  Lean.withoutExporting (Lean.Elab.Tactic.evalTactic t)

set_option maxHeartbeats 210000000 in
/-- Candidate negative rows for Appendix A.3. Each header has a 75-bit
key, a 3-bit action, then the depth. Actions in ascending order denote
failure of five quiet rounds, a quiet test, and tests forcing 4, 9, 14.
The respective row counts are 307, 1598, 35, 124 and 43.
The second reader gives each row's reply links, in 18-bit fields starting
at the low end, in PWBumps or PWReplies order. The last two readers give
links in PWNeg10.flatten and PWNeg11.flatten order. Each link encodes the
14-bit slot, a bit selecting the new table over PWBook, then a direction
g. Reflect the queried endpoint for g ≥ 3 and spin it g mod 3 times. -/
def PWNegBook : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) := by
  generate_negative_data run_tac
    let u := PWNeg11.flatten.map (4*PWOnes - ·)
    let v := PWNeg10.flatten.map (4*PWOnes - ·)
    let n11 := reps u
    let n10 := reps v
    let book := Array.ofFn (fun i : Fin 16381 => PWBook.1 i.val)
    let mut c := init book
    let m := rules c
    -- Warm the same cache on the positive representatives to fix which
    -- failing action is retained when several depths share a key.
    for (d,xs,want) in [(11,reps PWPos11.flatten,true),(10,reps PWPos10.flatten,true),
                          (11,n11,false),(10,n10,false)] do
      for x in xs do
        let (ok,t) := (search 113000 m d x).run c
        if t.size ≥ 113000 || ok != want then throwError "search failed at {d}, {x}"
        c := t
    let (ms,ds) := addSlots (Array.replicate 75 0) (Array.replicate 12 0) book true
    let some hs := reduceRows m c ms ds n11 n10 | throwError "row reduction failed"
    let counts := (List.range 5).map fun a => (hs.filter (fun e => act e == a)).size
    unless counts == [307,1598,35,124,43] && v.length == 8280 && u.length == 191 do
      throwError "unexpected table size, cache {c.size}, rows {counts}"
    let (ms,ds) := addSlots ms ds hs false
    let some ls := hs.mapM (linkRow ms ds) | throwError "missing reply witness"
    let some vs := v.mapM (witness ms ds[10]!) | throwError "missing stage ten witness"
    let some us := u.mapM (witness ms ds[11]!) | throwError "missing stage eleven witness"
    let block := reflectRows 12
    let top ← Lean.Meta.mkAppM ``Prod.mk #[block vs.toArray,block us.toArray]
    let tail ← Lean.Meta.mkAppM ``Prod.mk #[block ls,top]
    let src ← Lean.Meta.mkAppM ``Prod.mk #[block hs,tail]
    (← Lean.Elab.Tactic.getMainGoal).assign src

end ProtectiveWithdrawal.Cards
