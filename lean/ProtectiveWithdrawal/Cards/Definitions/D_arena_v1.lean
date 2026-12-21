module

public import ProtectiveWithdrawal.Cards.Definitions.D_packed_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- The fifteen possible packed adjustments, in holder order. -/
def PWBumps : List ℕ := (List.finRange 15).map PWBump

/-- Move the five lowest fields to the top. -/
def PWSpin (x : ℕ) : ℕ := x / 2^25 + (x % 2^25) * 2^50

/-- Reflect the reader positions by sending i to 2 - i modulo fifteen. -/
def PWFlip (x : ℕ) : ℕ :=
  (List.range 15).foldr (fun i a => ((x >>> (5 * ((17 - i) % 15))) &&& 31) + 32 * a) 0

/-- Can n consecutive quiet rounds end each day within four? -/
def PWLive : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, x => PWBumps.any fun b =>
      let y := PWPackedStep x b
      PWPackedWithin y 4 && PWLive n y

/-- Enumerate n-step words staying within six and returning within four,
from which five further quiet rounds are possible. -/
def PWPaths : ℕ → ℕ → List (List ℕ)
  | 0, x => if PWPackedWithin x 4 && PWLive 5 x then [[]] else []
  | n + 1, x => PWBumps.flatMap fun b =>
      let y := PWPackedStep x b
      if PWPackedWithin y 6 then (PWPaths n y).map (b :: ·) else []

/-- Candidate continuations after holder four is forced at zero. -/
def PWTails : List (List ℕ) := PWPaths 4 (PWPackedStep 0 (PWBump 4))

/-- Replay a word, checking capacity six after each step and four at the end. -/
def PWPlay : ℕ → List ℕ → Option ℕ
  | x, [] => if PWPackedWithin x 4 then some x else none
  | x, b :: bs =>
      let y := PWPackedStep x b
      if PWPackedWithin y 6 then PWPlay y bs else none

/-- Necessary closure conditions for a packed set containing zero in A.3.
Only holder four is tested directly in the forced branch. -/
def PWArena (V : ℕ → Prop) : Prop :=
  V 0 ∧ ∀ x, V x →
    V (PWSpin x) ∧ V (PWFlip x) ∧
    (∃ b ∈ PWBumps, PWPackedWithin (PWPackedStep x b) 4 = true ∧
      V (PWPackedStep x b)) ∧
    ∃ w ∈ PWTails, ∃ y, PWPlay x (PWBump 4 :: w) = some y ∧ V y

end ProtectiveWithdrawal.Cards
