module

public import ProtectiveWithdrawal.Cards.Definitions.D_recovery_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Evaluate the fifteen loads as base-32 coefficients, reader zero first
and least significant. Coefficients are not truncated. -/
def PWPack (x : PWRecState) : ℕ :=
  Fin.foldr 15 (fun i a => x i + 32 * a) 0

/-- The low bit in each five-bit field. -/
def PWOnes : ℕ := PWPack (fun _ => 1)

/-- The high bit in each five-bit field. -/
def PWTop : ℕ := 16 * PWOnes

/-- The adjustment for each reader, biased by sixteen. -/
def PWBump (e : PWReader 7) : ℕ :=
  PWPack (fun i => if PWDist e i % 2 = 1 then 13 else 18)

/-- Apply a packed adjustment, keeping the low four bits of a field
only when its high bit is set after addition. -/
def PWPackedStep (x b : ℕ) : ℕ :=
  let v := x + b
  v &&& (15 * ((v >>> 4) &&& PWOnes))

/-- Test that all high bits are clear after adding the capacity bias. -/
def PWPackedWithin (x c : ℕ) : Bool :=
  ((x + (15 - c) * PWOnes) &&& PWTop) == 0

/-- Test that all high bits are set after biased subtraction. -/
def PWPackedGE (x y : ℕ) : Bool :=
  ((x + PWTop - y) &&& PWTop) == PWTop

end ProtectiveWithdrawal.Cards
