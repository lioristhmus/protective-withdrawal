module

public import ProtectiveWithdrawal.Cards.Definitions.D_stages_v1
public import ProtectiveWithdrawal.Cards.Definitions.D_book_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Header and reply fields for each auxiliary row, then two root-link tables. -/
abbrev PWNegTable := (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)

/-- Both codes must lie in the cube. Direction g reflects y when g ≥ 3,
then rotates it g mod 3 times. The resulting state must dominate b. -/
def PWNegCompare (y b g : ℕ) : Bool :=
  let ok := fun z => (z &&& (7 * PWOnes)) == z && PWPackedWithin z 4
  let u := if g < 3 then y else PWFlip y
  let v := if g % 3 == 0 then u else if g % 3 == 1 then PWSpin u else PWSpin (PWSpin u)
  decide (g < 6) && ok y && ok b && PWPackedGE v b

/-- Check a comparison witness at depth j. The low 14 bits select a slot,
bit 14 chooses the auxiliary table when set, and the higher bits give
the direction. Book ranks are one-based, auxiliary depths zero-based. -/
def PWNegLink (t : PWNegTable) (j y cert : ℕ) : Bool :=
  let k := cert &&& 16383
  let g := cert >>> 15
  if cert &&& 16384 == 0 then
    let e := PWBook.1 k
    decide (k < 16381) && e != 0 && decide ((e >>> 78) ≤ j+1) &&
      PWNegCompare y (e &&& (2^75-1)) g
  else
    let e := t.1 k
    decide (k < 2107) && decide ((e >>> 78) ≤ j) &&
      PWNegCompare y (e &&& (2^75-1)) g

/-- Test all indexed replies to a given action. A failed play keeps
its position in the list and imposes no condition on the link. -/
def PWNegRowTest (a d : ℕ) (live : Bool) (bumps : List ℕ) (ws : List (List ℕ))
    (step : ℕ → ℕ) (within : ℕ → Bool) (play : List ℕ → Option ℕ)
    (link : ℕ → ℕ → Bool) : Bool :=
  if a == 0 then !live else
  decide (0 < d) && decide (a ≤ 4) &&
    if a == 1 then bumps.zipIdx.all fun p =>
      let y := step p.1
      !(within y) || link y p.2
    else ws.zipIdx.all fun p =>
      match play p.1 with
      | none => true
      | some y => link y p.2

/-- A header gives a 75-bit key, three action bits and a depth. Action
zero tests failure of five quiet days. Other actions require positive
depth and a link one level lower for every successful reply, indexed
in the full list of quiet moves or forced continuations respectively. -/
def PWNegRow (t : PWNegTable) (ws : List (List ℕ)) (i : ℕ) : Bool :=
  let e := t.1 i
  let x := e &&& (2^75-1)
  let a := (e >>> 75) &&& 7
  let d := e >>> 78
  PWNegRowTest a d (PWLive 5 x) PWBumps ws (PWPackedStep x) (fun y => PWPackedWithin y 4)
    (fun w => PWPlay (PWTurn x a) (PWBump 4 :: w))
    (fun y k => PWNegLink t (d-1) y (PWReadPart 18 (t.2.1 i) k))

end ProtectiveWithdrawal.Cards
