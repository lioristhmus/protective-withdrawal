module

public import ProtectiveWithdrawal.Cards.Theorems.T_replies

@[expose] public section

namespace ProtectiveWithdrawal.Cards

set_option Elab.async false
set_option maxHeartbeats 18000000

-- Keep the first free choice separate so each reduction tests only
-- three more holders and their quiet extensions.
private def branch (n x b : ℕ) : List (List ℕ) :=
  let y := PWPackedStep x b
  if PWPackedWithin y 6 then (PWPaths n y).map (b :: ·) else []

private def part := branch 3 (PWPackedStep 0 (PWBump 4))

private lemma joinMap {α β : Type} (xs : List α) (f : α → List β) :
    xs.flatMap f = (xs.map f).flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]

private lemma pathsByBranch (n x : ℕ) :
    PWPaths (n+1) x = (PWBumps.map (branch n x)).flatten := by
  rw [PWPaths]
  exact joinMap PWBumps (branch n x)

private lemma unpackParts :
    PWParts = [PWParts[0]?.getD [], PWParts[1]?.getD [], PWParts[2]?.getD [],
      PWParts[3]?.getD [], PWParts[4]?.getD [], PWParts[5]?.getD [],
      PWParts[6]?.getD [], PWParts[7]?.getD [], PWParts[8]?.getD [],
      PWParts[9]?.getD [], PWParts[10]?.getD [], PWParts[11]?.getD [],
      PWParts[12]?.getD [], PWParts[13]?.getD [], PWParts[14]?.getD []] := by
  decide +kernel

private lemma mapBumps {α : Type} (f : ℕ → α) :
    PWBumps.map f = [f (PWBump 0), f (PWBump 1), f (PWBump 2),
      f (PWBump 3), f (PWBump 4), f (PWBump 5), f (PWBump 6), f (PWBump 7),
      f (PWBump 8), f (PWBump 9), f (PWBump 10), f (PWBump 11),
      f (PWBump 12), f (PWBump 13), f (PWBump 14)] := by
  have h : List.finRange 15 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide +kernel
  simp only [PWBumps, h, List.map_cons, List.map_nil]

private lemma cellsAgree {α : Type}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : α}
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
    (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7)
    (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11)
    (h12 : a12 = b12) (h13 : a13 = b13) (h14 : a14 = b14) :
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] =
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] := by
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private lemma countReplies : PWReplies.length = 252 := by decide +kernel

private lemma cell0 : PWParts[0]?.getD [] = part (PWBump 0) := by decide +kernel
private lemma cell1 : PWParts[1]?.getD [] = part (PWBump 1) := by decide +kernel
private lemma cell2 : PWParts[2]?.getD [] = part (PWBump 2) := by decide +kernel
private lemma cell3 : PWParts[3]?.getD [] = part (PWBump 3) := by decide +kernel
private lemma cell4 : PWParts[4]?.getD [] = part (PWBump 4) := by decide +kernel
private lemma cell5 : PWParts[5]?.getD [] = part (PWBump 5) := by decide +kernel
private lemma cell6 : PWParts[6]?.getD [] = part (PWBump 6) := by decide +kernel
private lemma cell7 : PWParts[7]?.getD [] = part (PWBump 7) := by decide +kernel
private lemma cell8 : PWParts[8]?.getD [] = part (PWBump 8) := by decide +kernel
private lemma cell9 : PWParts[9]?.getD [] = part (PWBump 9) := by decide +kernel
private lemma cell10 : PWParts[10]?.getD [] = part (PWBump 10) := by decide +kernel
private lemma cell11 : PWParts[11]?.getD [] = part (PWBump 11) := by decide +kernel
private lemma cell12 : PWParts[12]?.getD [] = part (PWBump 12) := by decide +kernel
private lemma cell13 : PWParts[13]?.getD [] = part (PWBump 13) := by decide +kernel
private lemma cell14 : PWParts[14]?.getD [] = part (PWBump 14) := by decide +kernel

private lemma partsAgree : PWParts = PWBumps.map part :=
  (unpackParts.trans (cellsAgree cell0 cell1 cell2 cell3 cell4 cell5 cell6
    cell7 cell8 cell9 cell10 cell11 cell12 cell13 cell14)).trans (mapBumps part).symm

/-- Check each first choice separately in the kernel. Concatenation
then recovers the enumeration in the same order, with multiplicity. -/
theorem S_replies_v1 : T_replies :=
  ⟨(congrArg List.flatten partsAgree).trans (pathsByBranch 3 (PWPackedStep 0 (PWBump 4))).symm,
    countReplies⟩

end ProtectiveWithdrawal.Cards
