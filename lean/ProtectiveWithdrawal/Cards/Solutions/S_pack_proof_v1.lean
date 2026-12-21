module

public import ProtectiveWithdrawal.Cards.Theorems.T_pack_proof

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private def pack {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  Fin.foldr n (fun i a => x i + 32 * a) 0

private lemma pack_succ {n : ℕ} (x : Fin (n+1) → ℕ) :
    pack x = x 0 + 32 * pack (fun i : Fin n => x i.succ) := by
  unfold pack
  rw [Fin.foldr_succ]

private lemma pack_zero (n : ℕ) : pack (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack_succ, ih, Nat.mul_zero]

private lemma pack_add {n : ℕ} (x y : Fin n → ℕ) :
    pack x + pack y = pack (fun i => x i + y i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ, pack_succ y, pack_succ (fun i => x i + y i),
      ← ih (fun i => x i.succ) (fun i => y i.succ)]
    omega

private lemma pack_scale {n : ℕ} (c : ℕ) (x : Fin n → ℕ) :
    c * pack x = pack (fun i => c * x i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ, pack_succ (fun i => c * x i), Nat.mul_add,
      Nat.mul_left_comm c 32, ih]

private lemma pack_sub {n : ℕ} (x y : Fin n → ℕ) (h : ∀ i, y i ≤ x i) :
    pack x - pack y = pack (fun i => x i - y i) := by
  have he : pack (fun i => x i - y i) + pack y = pack x := by
    rw [pack_add]
    exact congrArg pack (funext fun i => Nat.sub_add_cancel (h i))
  omega

private lemma pack_eq {n : ℕ} (x y : Fin n → ℕ)
    (hx : ∀ i, x i < 32) (hy : ∀ i, y i < 32) :
    pack x = pack y ↔ ∀ i, x i = y i := by
  refine ⟨?_, fun h => congrArg pack (funext h)⟩
  induction n with
  | zero => exact fun _ i => Fin.elim0 i
  | succ n ih =>
    rw [pack_succ, pack_succ y, Fin.forall_fin_succ]
    intro he
    have h₁ := hx 0
    have h₂ := hy 0
    have h0 := congrArg (fun a => a % 32) he
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at h0
    refine ⟨h0, ih (fun i => x i.succ) (fun i => y i.succ)
      (fun i => hx i.succ) (fun i => hy i.succ) ?_⟩
    omega

-- Quotient and remainder separate a five-bit field from all higher fields.
private lemma and_head (x y u v : ℕ) (hx : x < 32) (hy : y < 32) :
    ((x + 32 * u) &&& (y + 32 * v)) = (x &&& y) + 32 * (u &&& v) := by
  have hm (a b : ℕ) : (a &&& b) % 32 = (a % 32) &&& (b % 32) :=
    Nat.and_mod_two_pow (n := 5)
  have hd (a b : ℕ) : (a &&& b) / 32 = (a / 32) &&& (b / 32) :=
    Nat.and_div_two_pow (n := 5)
  refine (Nat.mod_add_div _ 32).symm.trans ?_
  rw [hm, hd, show (x + 32 * u) % 32 = x by omega,
    show (y + 32 * v) % 32 = y by omega,
    show (x + 32 * u) / 32 = u by omega,
    show (y + 32 * v) / 32 = v by omega]

private lemma pack_and {n : ℕ} (x y : Fin n → ℕ)
    (hx : ∀ i, x i < 32) (hy : ∀ i, y i < 32) :
    (pack x &&& pack y) = pack (fun i => x i &&& y i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ, pack_succ y, pack_succ (fun i => x i &&& y i),
      and_head _ _ _ _ (hx 0) (hy 0),
      ih (fun i => x i.succ) (fun i => y i.succ)
        (fun i => hx i.succ) (fun i => hy i.succ)]

private lemma field (d : ℕ) (hd : d < 32) :
    (d &&& 16) = 16 * (d / 16) ∧ (d &&& (15 * (d / 16))) = d - 16 := by
  have h : ∀ i : Fin 32, (i.val &&& 16) = 16 * (i.val / 16) ∧
      (i.val &&& (15 * (i.val / 16))) = i.val - 16 := by decide +kernel
  exact h ⟨d, hd⟩

private lemma pack_top {n : ℕ} (x : Fin n → ℕ) (hx : ∀ i, x i < 32) :
    (pack x &&& (16 * pack (fun _ : Fin n => 1))) =
      16 * pack (fun i => x i / 16) := by
  rw [pack_scale, pack_scale, pack_and _ (fun _ => 16 * 1) hx (fun _ => by decide)]
  exact congrArg pack (funext fun i => (field _ (hx i)).1)

private lemma pack_gate {n : ℕ} (x : Fin n → ℕ) (hx : ∀ i, x i < 32) :
    (pack x &&& (15 * ((pack x >>> 4) &&& pack (fun _ : Fin n => 1)))) =
      pack (fun i => x i - 16) := by
  have shift (a : ℕ) : (16 * a) >>> 4 = a := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel_left a (show 0 < 16 by decide)
  have mask := congrArg (fun a : ℕ => a >>> 4) (pack_top x hx)
  rw [Nat.shiftRight_and_distrib, shift, shift] at mask
  rw [mask, pack_scale, pack_and _ _ hx]
  · exact congrArg pack (funext fun i => (field _ (hx i)).2)
  · intro i
    have := hx i
    omega

private lemma pack_test {n : ℕ} (x : Fin n → ℕ) (hx : ∀ i, x i < 32)
    (b : ℕ) (hb : b ≤ 1) :
    ((pack x &&& (16 * pack (fun _ : Fin n => 1))) = 16 * pack (fun _ : Fin n => b))
      ↔ ∀ i, x i / 16 = b := by
  rw [pack_top x hx, Nat.mul_right_inj (show 16 ≠ 0 by decide)]
  exact pack_eq _ _ (fun i => by have := hx i; omega) (fun _ => by omega)

/-- Induct on the field count for packing and masking. Each bias puts
the relevant comparison in the high bit without crossing a field boundary.
The update replicates that bit across the four low positions. -/
theorem S_pack_proof_v1 : T_pack_proof := by
  refine ⟨pack_zero 15, ?_, ?_, ?_⟩
  · intro x hx e
    let b : PWRecState := fun i => if PWDist e i % 2 = 1 then 13 else 18
    have h (i) : x i + b i < 32 := by
      have := hx i
      unfold b
      split <;> omega
    change ((pack x + pack b) &&& (15 * (((pack x + pack b) >>> 4) &&&
      pack (fun _ : Fin 15 => 1)))) = pack (PWRecStep x e)
    rw [pack_add, pack_gate _ h]
    apply congrArg pack
    funext i
    unfold b PWRecStep
    split <;> omega
  · intro x hx c hc
    have h (i) : x i + (15 - c) * 1 < 32 := by have := hx i; omega
    change (((pack x + (15 - c) * pack (fun _ : Fin 15 => 1)) &&&
      (16 * pack (fun _ : Fin 15 => 1))) == 0) = true ↔ _
    rw [beq_iff_eq, pack_scale, pack_add]
    have t := pack_test _ h 0 (by decide)
    rw [pack_zero, Nat.mul_zero] at t
    rw [t]
    exact forall_congr' fun i => by have := hx i; omega
  · intro x y hx hy
    have hl (i) : y i ≤ x i + 16 * 1 := by have := hy i; omega
    have h (i) : x i + 16 * 1 - y i < 32 := by have := hx i; omega
    let m := pack (fun _ : Fin 15 => 1)
    change (((pack x + 16 * m - pack y) &&& (16 * m)) == 16 * m) = true ↔ _
    have add : pack x + 16 * m = pack (fun i => x i + 16 * 1) := by
      unfold m
      rw [pack_scale, pack_add]
    rw [beq_iff_eq, add, pack_sub _ _ hl, pack_test _ h 1 (by decide)]
    exact forall_congr' fun i => by have := hx i; omega

end ProtectiveWithdrawal.Cards
