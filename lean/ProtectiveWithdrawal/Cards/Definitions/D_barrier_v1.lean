module

public import ProtectiveWithdrawal.Cards.Definitions.D_arena_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- A table of entries and an auxiliary table of index offsets. -/
abbrev PWTable := (ℕ → ℕ) × (ℕ → ℕ)

/-- Take the least of three rotations of the state and its reflection. -/
def PWOrbit (x : ℕ) : ℕ :=
  let s := fun y => min y (min (PWSpin y) (PWSpin (PWSpin y)))
  min (s x) (s (PWFlip x))

/-- Choose the rotation before forcing holder four. -/
def PWTurn (x a : ℕ) : ℕ :=
  if a == 2 then x else if a == 3 then PWSpin x else PWSpin (PWSpin x)

/-- Select the slot to inspect for a given key. -/
def PWIndex (t : PWTable) (z : ℕ) : ℕ :=
  (z + t.2 ((z ^^^ (z >>> 1)) % 8191)) % 16381

/-- Require a nonempty slot with the exact orbit key and a smaller rank. -/
def PWEarlier (t : PWTable) (r y : ℕ) : Bool :=
  let z := PWOrbit y
  let e := t.1 (PWIndex t z)
  e != 0 && (e &&& (2^75 - 1)) == z && decide ((e >>> 78) < r)

/-- Each occupied slot must exclude five quiet rounds, or refer only to
lower ranks for every admissible reply to the specified move. -/
def PWValid (t : PWTable) (ws : List (List ℕ)) (i : ℕ) : Bool :=
  let e := t.1 i
  if e == 0 then true else
  let x := e &&& (2^75 - 1)
  let r := e >>> 78
  let a := (e >>> 75) &&& 7
  if a == 0 then !(PWLive 5 x)
  else if a == 1 then PWBumps.all fun b =>
    let y := PWPackedStep x b
    !(PWPackedWithin y 4) || PWEarlier t r y
  else ws.all fun w =>
    match PWPlay (PWTurn x a) (PWBump 4 :: w) with
    | none => true
    | some y => PWEarlier t r y

/-- Check n consecutive slots starting at s. -/
def PWBatch (t : PWTable) (ws : List (List ℕ)) (s n : ℕ) : Bool :=
  (List.range n).all fun i => PWValid t ws (s + i)

end ProtectiveWithdrawal.Cards
