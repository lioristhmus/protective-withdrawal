module

public import ProtectiveWithdrawal.Cards.Theorems.T_quiet_data
meta import ProtectiveWithdrawal.Cards.Definitions.D_quiet_v1
meta import ProtectiveWithdrawal.Cards.Definitions.D_box_count_v1
import Lean

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/- Build a candidate by propagating maximal suffixes in descending order.
The search runs at elaboration time and contributes only numerical data. -/

private def guardBits := (List.range 15).foldl (fun a i => a + (16 <<< (5*i))) 0
private def dominates (x y : Nat) : Bool := ((x+guardBits-y) &&& guardBits) == guardBits

private def prune (xs : List Nat) (k budget : Nat) : Option (List Nat × Nat) := Id.run do
  let mut ys : List Nat := []
  let mut used := 0
  for x in xs do
    if (x &&& 31) ≥ k then
      let y := x >>> 5
      let mut keep := true
      for z in ys do
        if used == budget then return none
        used := used+1
        if dominates z y then
          keep := false
          break
      if keep then ys := y :: ys
  return some (ys.reverse, used)

private def makeGraph (boxes : List Nat) (depth : Nat) : Option (List (List (List Nat))) := Id.run do
  let mut current := #[boxes.reverse]
  let mut out := []
  let mut nodes := 1
  for _ in List.range depth do
    let mut used := 0
    let mut nextIds : Std.HashMap (List Nat) Nat := {}
    let mut layer := #[]
    let mut rows := #[]
    for m in current do
      let mut row := 0
      for k in List.range 5 do
        let some (q, c) := prune m k (3000000-used) | return none
        used := used+c
        if !q.isEmpty then
          if !nextIds.contains q then
            if nodes + layer.size ≥ 50000 || layer.size ≥ 511 then return none
            layer := layer.push q
            nextIds := nextIds.insert q layer.size
          row := row + (nextIds.getD q 0 <<< (9*k))
      rows := rows.push row
    nodes := nodes + layer.size
    current := layer
    out := (List.range ((rows.size+31)/32)).map (fun j =>
      (rows.extract (32*j) (32*j+32)).toList) :: out
  return some out.reverse

/- Structural recursion exposes the list operations to kernel reduction. -/
private def combine : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | n+1, x::xs, y::ys =>
    if x ≤ y then x :: combine n xs (y::ys) else y :: combine n (x::xs) ys

private theorem combine_eq (n : Nat) (xs ys : List Nat) (h : xs.length + ys.length < n) :
    combine n xs ys = xs.merge ys := by
  induction n generalizing xs ys with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => simp [combine]
    | cons x xs =>
      cases ys with
      | nil => simp [combine]
      | cons y ys =>
        simp only [List.length_cons] at h
        rw [combine, List.cons_merge_cons]
        simp only [decide_eq_true_eq]
        split
        · rw [ih _ _ (by simp only [List.length_cons]; omega)]
        · rw [ih _ _ (by simp only [List.length_cons]; omega)]

private def order : Nat → List Nat → List Nat
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [a] => [a]
  | n+1, a::b::xs =>
    let ys := a::b::xs
    let k := (ys.length + 1)/2
    combine (ys.length + 1) (order n (ys.take k)) (order n (ys.drop k))

private theorem order_eq (n : Nat) (xs : List Nat) (h : xs.length ≤ 2^n) :
    order n xs = xs.mergeSort := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [order]
    | cons a xs =>
      cases xs with
      | nil => simp [order]
      | cons => simp at h
  | succ n ih =>
    match xs with
    | [] => simp [order]
    | [a] => simp [order]
    | a::b::xs =>
      rw [Nat.pow_succ] at h
      let ys := a::b::xs
      let k := (ys.length + 1)/2
      have hl : (ys.take k).length ≤ 2 ^ n := by
        rw [List.length_take]
        change ys.length ≤ 2 ^ n * 2 at h
        dsimp [k]
        omega
      have hr : (ys.drop k).length ≤ 2 ^ n := by
        rw [List.length_drop]
        change ys.length ≤ 2 ^ n * 2 at h
        dsimp [k]
        omega
      change combine (ys.length + 1) (order n (ys.take k)) (order n (ys.drop k)) = ys.mergeSort
      rw [ih _ hl, ih _ hr, combine_eq _ _ _ (by
        rw [List.length_mergeSort, List.length_mergeSort, List.length_take, List.length_drop]
        omega)]
      let r : Nat → Nat → Bool := fun a b => decide (a ≤ b)
      have tr : ∀ a b c, r a b → r b c → r a c := by
        simp only [r, decide_eq_true_eq]
        exact fun _ _ _ => Nat.le_trans
      have tot : ∀ a b, (r a b || r b a) = true := by
        simp only [r, Bool.or_eq_true, decide_eq_true_eq]
        exact Nat.le_total
      apply List.Perm.eq_of_pairwise (le := fun a b => r a b = true)
      · simp only [r, decide_eq_true_eq]
        exact fun _ _ _ _ => Nat.le_antisymm
      · exact List.pairwise_merge tr tot _ _ (List.pairwise_mergeSort tr tot _)
          (List.pairwise_mergeSort tr tot _)
      · exact List.pairwise_mergeSort tr tot ys
      · refine List.Perm.trans (List.merge_perm_append r) (List.Perm.trans
          ((List.mergeSort_perm _ _).append (List.mergeSort_perm _ _)) ?_)
        rw [List.take_append_drop]
        exact (List.mergeSort_perm _ _).symm

set_option maxRecDepth 4096 in
private noncomputable def sorted : List Nat := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr PWQuietBoxes.mergeSort)

set_option maxHeartbeats 5000000 in
private theorem sorted_eq : PWQuietBoxes.mergeSort = sorted := by
  rw [← order_eq 10 _ (by decide +kernel)]
  decide +kernel

/- Each candidate table is a literal snapshot. Checking one equation at a
time lets the kernel release intermediate reductions after each layer. -/
private abbrev Table := List (List PWBoxNode)
private abbrev Diagram := List (List (List Nat))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private noncomputable def candidate : Diagram × List Table := by
  run_tac
    let xs := PWQuietBoxes.mergeSort
    let some g := makeGraph xs 15 | throwError "diagram construction failed"
    let mut t := PWBoxRun xs 15 []
    let mut ts := [t]
    for (rows,i) in g.zipIdx.reverse do
      t := PWBoxLayer xs i rows t
      ts := t :: ts
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr (g, ts))

private noncomputable def graph : Diagram := candidate.1
private noncomputable def answer (i : Nat) : Table := candidate.2.getD i []
private noncomputable def run (i : Nat) : Table := PWBoxRun sorted i (graph.drop i)

private theorem step (i : Nat) (h : i < graph.length)
    (next : run (i+1) = answer (i+1))
    (check : PWBoxLayer sorted i graph[i] (answer (i+1)) = answer i) :
    run i = answer i := by
  unfold run at *
  rw [List.drop_eq_getElem_cons h, PWBoxRun, next, check]

private theorem base : run 15 = answer 15 := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem row14 : run 14 = answer 14 :=
  step 14 (by decide +kernel) base (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row13 : run 13 = answer 13 :=
  step 13 (by decide +kernel) row14 (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row12 : run 12 = answer 12 :=
  step 12 (by decide +kernel) row13 (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row11 : run 11 = answer 11 :=
  step 11 (by decide +kernel) row12 (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row10 : run 10 = answer 10 :=
  step 10 (by decide +kernel) row11 (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row9 : run 9 = answer 9 :=
  step 9 (by decide +kernel) row10 (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row8 : run 8 = answer 8 :=
  step 8 (by decide +kernel) row9 (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row7 : run 7 = answer 7 :=
  step 7 (by decide +kernel) row8 (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row6 : run 6 = answer 6 :=
  step 6 (by decide +kernel) row7 (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row5 : run 5 = answer 5 :=
  step 5 (by decide +kernel) row6 (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row4 : run 4 = answer 4 :=
  step 4 (by decide +kernel) row5 (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row3 : run 3 = answer 3 :=
  step 3 (by decide +kernel) row4 (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row2 : run 2 = answer 2 :=
  step 2 (by decide +kernel) row3 (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row1 : run 1 = answer 1 :=
  step 1 (by decide +kernel) row2 (by decide +kernel)

set_option maxHeartbeats 5000000 in
private theorem row0 : run 0 = answer 0 :=
  step 0 (by decide +kernel) row1 (by decide +kernel)

/-- Verify the sorted data, each transition and the final coverage and count. -/
theorem S_quiet_data_v1 : T_quiet_data := by
  refine ⟨graph, by decide +kernel, ?_⟩
  have root : PWBoxRun sorted 0 graph = answer 0 := by
    simpa only [run, List.drop_zero] using row0
  unfold PWBoxCheck
  rw [sorted_eq, root]
  decide +kernel

end ProtectiveWithdrawal.Cards
