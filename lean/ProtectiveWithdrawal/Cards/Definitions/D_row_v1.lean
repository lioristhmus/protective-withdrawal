module

public import ProtectiveWithdrawal.Cards.Definitions.D_barrier_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Check a slot using the given tests and transitions. The low 75 bits
store the state, the next three select the action and the rest store the rank.
An empty slot passes, as does a failed play in the forced branch. -/
def PWRowTest (live : ℕ → ℕ → Bool) (bumps : List ℕ) (step : ℕ → ℕ → ℕ)
    (within : ℕ → ℕ → Bool) (earlier : PWTable → ℕ → ℕ → Bool)
    (turn : ℕ → ℕ → ℕ) (play : ℕ → List ℕ → Option ℕ) (first : ℕ)
    (t : PWTable) (ws : List (List ℕ)) (i : ℕ) : Bool :=
  let e := t.1 i
  if e == 0 then true else
  let x := e &&& (2^75 - 1)
  let r := e >>> 78
  let a := (e >>> 75) &&& 7
  if a == 0 then !(live 5 x)
  else if a == 1 then bumps.all fun b =>
    let y := step x b
    !(within y 4) || earlier t r y
  else ws.all fun w =>
    match play (turn x a) (first :: w) with
    | none => true
    | some y => earlier t r y

/-- Use the packed game and force holder four after the indicated rotation. -/
def PWRow (t : PWTable) (ws : List (List ℕ)) (i : ℕ) : Bool :=
  PWRowTest PWLive PWBumps PWPackedStep PWPackedWithin PWEarlier PWTurn PWPlay (PWBump 4) t ws i

/-- Check n consecutive slots starting at s. -/
def PWRowBatch (t : PWTable) (ws : List (List ℕ)) (s n : ℕ) : Bool :=
  (List.range n).all fun i => PWRow t ws (s + i)

end ProtectiveWithdrawal.Cards
