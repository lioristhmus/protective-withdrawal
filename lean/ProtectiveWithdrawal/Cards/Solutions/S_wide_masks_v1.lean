module

public import ProtectiveWithdrawal.Cards.Theorems.T_wide_masks
meta import ProtectiveWithdrawal.Cards.Definitions.D_frontier_v1
import Lean

@[expose] public section

namespace ProtectiveWithdrawal.Cards

set_option compiler.extract_closed false
set_option Elab.async false

-- Read the low bits from each block, accumulating into one natural number.
private def digitCol (s k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add (Nat.shiftLeft (digitCol s k xs) 1)
      (Bool.toNat (Nat.beq (Nat.land (Nat.shiftRight x s) 31) k))

private def across (s k : Nat) : List (List Nat) → Nat
  | [] => 0
  | b :: bs => Nat.add (Nat.shiftLeft (across s k bs) b.length) (digitCol s k b)

private def firstBox : List (List Nat) → Option Nat
  | [] => none
  | [] :: bs => firstBox bs
  | (x :: _) :: _ => some x

private def joint (s x : Nat) : Option Nat → Nat
  | none => 0
  | some y => Bool.toNat (Nat.beq (Nat.shiftRight x s) (Nat.shiftRight y s))

private def links (s : Nat) (next : Option Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add (Nat.shiftLeft (links s next xs) 1)
      (joint s x (xs.head?.or next))

private def adj (s : Nat) : List (List Nat) → Nat
  | [] => 0
  | b :: bs => Nat.add (Nat.shiftLeft (adj s bs) b.length)
      (links s (firstBox bs) b)

private def entry (bs : List (List Nat)) (i k : Nat) : Nat :=
  if k == 5 then adj (5*(i+1)) bs else across (5*i) k bs

private lemma shift (m n c d : Nat) :
    (m <<< (n+1)) + ((c <<< 1) + d) = 2 * ((m <<< n) + c) + d := by
  simp only [Nat.shiftLeft_eq, Nat.pow_succ, Nat.pow_zero,
    ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_add, Nat.add_assoc]

private def marked (s k : Nat) (xs : List Nat) : Nat :=
  PWBoxBits (xs.map fun x => ((x >>> s) &&& 31) == k)

private lemma mark_append (s k : Nat) (b xs : List Nat) :
    (marked s k xs <<< b.length) + digitCol s k b = marked s k (b ++ xs) := by
  induction b with
  | nil => simp [digitCol]
  | cons x b ih =>
    change (marked s k xs <<< (b.length+1)) +
        ((digitCol s k b <<< 1) + (((x >>> s) &&& 31) == k).toNat) =
      2 * marked s k (b ++ xs) + (((x >>> s) &&& 31) == k).toNat
    rw [shift, ih]

private lemma across_eq (s k : Nat) (bs : List (List Nat)) :
    across s k bs = marked s k bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (across s k bs <<< b.length) + digitCol s k b = marked s k (b ++ bs.flatten)
    rw [ih, mark_append]

private def joined (s : Nat) (xs : List Nat) : Nat :=
  PWBoxBits (xs.zipWith (fun x y => (x >>> s) == (y >>> s)) xs.tail)

private lemma joined_cons (s x : Nat) (xs : List Nat) :
    joined s (x :: xs) = 2 * joined s xs + joint s x xs.head? := by
  cases xs <;> rfl

-- Include the link across the block boundary, or a zero when no successor exists.
private lemma join_append (s : Nat) (b xs : List Nat) :
    (joined s xs <<< b.length) + links s xs.head? b = joined s (b ++ xs) := by
  induction b with
  | nil => simp [links]
  | cons x b ih =>
    have head : b.head?.or xs.head? = (b ++ xs).head? := by cases b <;> rfl
    change (joined s xs <<< (b.length+1)) +
        ((links s xs.head? b <<< 1) + joint s x (b.head?.or xs.head?)) =
      joined s (x :: (b ++ xs))
    rw [shift, ih, head, joined_cons]

private lemma first_eq (bs : List (List Nat)) : firstBox bs = bs.flatten.head? := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | nil => exact ih
    | cons => rfl

private lemma adj_eq (s : Nat) (bs : List (List Nat)) :
    adj s bs = joined s bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (adj s bs <<< b.length) + links s (firstBox bs) b =
      joined s (b ++ bs.flatten)
    rw [ih, first_eq, join_append]

private lemma at_member {α : Type} (f g : Nat → α) (xs : List Nat) (k : Nat)
    (e : xs.map f = xs.map g) (h : k ∈ xs) : f k = g k := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.cons.inj e
    rcases List.mem_cons.mp h with rfl | h
    · exact hx
    · exact ih ht h

private def expand (f : Nat → Nat → Nat) (i k : Nat) : Nat × Nat :=
  (f i k, PWBoxSpread 14 1 (f i 5) (f i k))

private def table (f : Nat → Nat → Nat × Nat) :=
  (List.range 15).map fun i => (List.range 5).map (f i)

private def readMasks (m : Nat → List (Nat × Nat)) (i k : Nat) :=
  (m i).getD k (0,0)

private def rowEq (bs : List (List Nat)) (f : Nat → Nat → Nat) (i : Nat) : Prop :=
  ∀ k < 6, entry bs i k = f i k

private lemma finish (bs : List (List Nat)) (f : Nat → Nat → Nat)
    (m : Nat → List (Nat × Nat)) (e : table (expand f) = table (readMasks m))
    (h : ∀ i < 15, rowEq bs f i) : PWWideMasks bs.flatten m := by
  intro i hi k hk
  have r := at_member (fun j => (List.range 5).map (expand f j))
    (fun j => (List.range 5).map (readMasks m j)) _ i e (List.mem_range.mpr hi)
  have c := at_member (expand f i) (readMasks m i) _ k r (List.mem_range.mpr hk)
  change readMasks m i k = _
  have ne : (k == 5) = false := by simp [Nat.ne_of_lt hk]
  rw [← c, expand, ← h i hi k (Nat.lt_succ_of_lt hk), ← h i hi 5 (by decide)]
  simp only [entry, ne, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true,
    across_eq, adj_eq]
  rfl

private lemma six {bs : List (List Nat)} {f : Nat → Nat → Nat} {i : Nat}
    (e0 : entry bs i 0 = f i 0) (e1 : entry bs i 1 = f i 1)
    (e2 : entry bs i 2 = f i 2) (e3 : entry bs i 3 = f i 3)
    (e4 : entry bs i 4 = f i 4) (e5 : entry bs i 5 = f i 5) : rowEq bs f i := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma extend {p : Nat → Prop} {n : Nat}
    (h : ∀ i < n, p i) (hn : p n) : ∀ i < n+1, p i := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
  · exact h i hi
  · exact hn

private lemma fifteen {p : Nat → Prop}
    (e0 : p 0) (e1 : p 1) (e2 : p 2) (e3 : p 3) (e4 : p 4)
    (e5 : p 5) (e6 : p 6) (e7 : p 7) (e8 : p 8) (e9 : p 9)
    (e10 : p 10) (e11 : p 11) (e12 : p 12) (e13 : p 13) (e14 : p 14) :
    ∀ i < 15, p i := by
  have h0 : ∀ i < 0, p i := fun i hi => (Nat.not_lt_zero i hi).elim
  have h5 := extend (extend (extend (extend (extend h0 e0) e1) e2) e3) e4
  have h10 := extend (extend (extend (extend (extend h5 e5) e6) e7) e8) e9
  exact extend (extend (extend (extend (extend h10 e10) e11) e12) e13) e14

-- Freeze the six columns before checking each of them against its blocked
-- computation. This bounds the size of each reduction in the kernel.

set_option maxHeartbeats 30000000 in
private noncomputable def negCols : List (List Nat) := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign
      (Lean.toExpr ((List.range 15).map fun i => (List.range 6).map (entry PWNeg10 i)))

private noncomputable def neg (i k : Nat) := (negCols.getD i []).getD k 0

set_option maxHeartbeats 30000000

-- Six kernel checks per reader. The sixth column stores the links.
private theorem n0 : rowEq PWNeg10 neg 0 := by apply six <;> decide +kernel
private theorem n1 : rowEq PWNeg10 neg 1 := by apply six <;> decide +kernel
private theorem n2 : rowEq PWNeg10 neg 2 := by apply six <;> decide +kernel
private theorem n3 : rowEq PWNeg10 neg 3 := by apply six <;> decide +kernel
private theorem n4 : rowEq PWNeg10 neg 4 := by apply six <;> decide +kernel
private theorem n5 : rowEq PWNeg10 neg 5 := by apply six <;> decide +kernel
private theorem n6 : rowEq PWNeg10 neg 6 := by apply six <;> decide +kernel
private theorem n7 : rowEq PWNeg10 neg 7 := by apply six <;> decide +kernel
private theorem n8 : rowEq PWNeg10 neg 8 := by apply six <;> decide +kernel
private theorem n9 : rowEq PWNeg10 neg 9 := by apply six <;> decide +kernel
private theorem n10 : rowEq PWNeg10 neg 10 := by apply six <;> decide +kernel
private theorem n11 : rowEq PWNeg10 neg 11 := by apply six <;> decide +kernel
private theorem n12 : rowEq PWNeg10 neg 12 := by apply six <;> decide +kernel
private theorem n13 : rowEq PWNeg10 neg 13 := by apply six <;> decide +kernel
private theorem n14 : rowEq PWNeg10 neg 14 := by apply six <;> decide +kernel

private theorem negMasks : PWWideMasks PWNeg10.flatten PWWideNegMasks := by
  refine finish PWNeg10 neg PWWideNegMasks ?_ ?_
  · decide +kernel
  · exact fifteen (p := rowEq PWNeg10 neg)
      n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14

set_option maxHeartbeats 30000000 in
private noncomputable def posCols : List (List Nat) := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign
      (Lean.toExpr ((List.range 15).map fun i => (List.range 6).map (entry PWPos10 i)))

private noncomputable def pos (i k : Nat) := (posCols.getD i []).getD k 0

private theorem p0 : rowEq PWPos10 pos 0 := by apply six <;> decide +kernel
private theorem p1 : rowEq PWPos10 pos 1 := by apply six <;> decide +kernel
private theorem p2 : rowEq PWPos10 pos 2 := by apply six <;> decide +kernel
private theorem p3 : rowEq PWPos10 pos 3 := by apply six <;> decide +kernel
private theorem p4 : rowEq PWPos10 pos 4 := by apply six <;> decide +kernel
private theorem p5 : rowEq PWPos10 pos 5 := by apply six <;> decide +kernel
private theorem p6 : rowEq PWPos10 pos 6 := by apply six <;> decide +kernel
private theorem p7 : rowEq PWPos10 pos 7 := by apply six <;> decide +kernel
private theorem p8 : rowEq PWPos10 pos 8 := by apply six <;> decide +kernel
private theorem p9 : rowEq PWPos10 pos 9 := by apply six <;> decide +kernel
private theorem p10 : rowEq PWPos10 pos 10 := by apply six <;> decide +kernel
private theorem p11 : rowEq PWPos10 pos 11 := by apply six <;> decide +kernel
private theorem p12 : rowEq PWPos10 pos 12 := by apply six <;> decide +kernel
private theorem p13 : rowEq PWPos10 pos 13 := by apply six <;> decide +kernel
private theorem p14 : rowEq PWPos10 pos 14 := by apply six <;> decide +kernel

private theorem posMasks : PWWideMasks PWPos10.flatten PWWidePosMasks := by
  refine finish PWPos10 pos PWWidePosMasks ?_ ?_
  · decide +kernel
  · exact fifteen (p := rowEq PWPos10 pos)
      p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14

/-- The columns agree with the flattened lists even at block boundaries.
Check both expansions against the stored tables and sum the block lengths. -/
theorem S_wide_masks_v1 : T_wide_masks := by
  refine ⟨posMasks, negMasks, ?_⟩
  simp only [List.length_flatten]
  decide +kernel

end ProtectiveWithdrawal.Cards
