module

public import ProtectiveWithdrawal.Cards.Theorems.T_count_from_corners
public import ProtectiveWithdrawal.Cards.Theorems.T_packed_stages
public import ProtectiveWithdrawal.Cards.Theorems.T_terminal
import Mathlib.Data.Sum.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private def fields {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  Fin.foldr n (fun i a => x i + 32 * a) 0

private lemma fields_cons {n : ℕ} (x : Fin (n+1) → ℕ) :
    fields x = x 0 + 32 * fields (fun i : Fin n => x i.succ) := by
  unfold fields
  rw [Fin.foldr_succ]

private lemma read_field {n : ℕ} (x : Fin n → ℕ) (hx : ∀ i, x i ≤ 4) (i : Fin n) :
    (fields x / 32 ^ i.val) % 32 = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have h0 : x 0 < 32 := Nat.lt_of_le_of_lt (hx 0) (by decide)
    rw [fields_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.val_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h0]
    · rw [Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih (fun i : Fin n => x i.succ) (fun i => hx i.succ) j

private lemma fields_reflect {n : ℕ} (x : Fin n → ℕ) (hx : ∀ i, x i ≤ 4) :
    fields (fun i => 4 - x i) + fields x = 4 * fields (fun _ : Fin n => 1) := by
  induction n with
  | zero => simp [fields]
  | succ n ih =>
    have h := ih (fun i : Fin n => x i.succ) (fun i => hx i.succ)
    have h0 := hx 0
    rw [fields_cons, fields_cons x, fields_cons (fun _ : Fin (n+1) => 1)]
    omega

private def cube (x : PWRecState) := ∀ i, x i ≤ 4
private def mirror (x : PWRecState) : PWRecState := fun i => 4 - x i
private def boxes (L : List ℕ) (x : PWRecState) :=
  ∃ b ∈ L, ∀ i, x i ≤ ((b >>> (5*i.val)) &&& 31)

private lemma pack_mirror (x : PWRecState) (hx : cube x) :
    PWPack (mirror x) = 4 * PWOnes - PWPack x := by
  have h : PWPack (mirror x) + PWPack x = 4 * PWOnes := fields_reflect x hx
  exact Nat.eq_sub_of_add_eq h

private lemma under_corner (x y : PWRecState) (hy : cube y)
    (h : ∀ i, x i ≤ ((PWPack y >>> (5*i.val)) &&& 31)) : ∀ i, x i ≤ y i := by
  intro i
  apply Nat.le_trans (h i)
  apply Nat.le_of_eq
  change ((PWPack y >>> (5 * i.val)) &&& (2^5 - 1)) = y i
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact read_field y hy i

-- The two disjoint images in the cube give the upper bound. The lower
-- bound only needs an inclusion. Neither argument counts a corner twice.
private lemma count_bounds {L R A : PWRecState → Prop} {c : ℕ}
    (ha : ∀ x, A x → cube x)
    (hl : ∀ x, L x → A x)
    (hr : ∀ x, R x → cube x ∧ ¬ A (mirror x))
    (cl : Nat.card (Subtype L) = c) (cr : Nat.card (Subtype R) + c = 5^15) :
    Nat.card (Subtype A) = c := by
  let f : Subtype A → Fin 15 → Fin 5 :=
    fun x i => ⟨x.val i, Nat.lt_succ_of_le (ha x.val x.property i)⟩
  let g : Subtype R → Fin 15 → Fin 5 :=
    fun x i => ⟨4 - x.val i, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    funext i
    have he : 4 - x.val i = 4 - y.val i := congrArg Fin.val (congrFun h i)
    have hx := (hr x.val x.property).1 i
    have hy := (hr y.val y.property).1 i
    omega
  have sep (x : Subtype A) (y : Subtype R) : f x ≠ g y := by
    intro h
    have e : x.val = mirror y.val := funext fun i => congrArg Fin.val (congrFun h i)
    exact (hr y.val y.property).2 (e ▸ x.property)
  have : Finite (Subtype A) := Finite.of_injective f hf
  have : Finite (Subtype R) := Finite.of_injective g hg
  have upper := Nat.card_le_card_of_injective _ (hf.sumElim hg sep)
  rw [Nat.card_sum, Nat.card_fun, Nat.card_fin, Nat.card_fin] at upper
  let incl : Subtype L → Subtype A := fun x => ⟨x.val, hl x.val x.property⟩
  have hi : Function.Injective incl := by
    intro x y h
    have he := congrArg (fun z : Subtype A => z.val) h
    exact Subtype.ext he
  have lower := Nat.card_le_card_of_injective incl hi
  omega

/-- Decode each corner in the cube. Downward closure includes the first
union and excludes the reflection of the second. Their prescribed volumes
exhaust the cube, so both bounds on the size of the iterate are sharp. -/
theorem S_count_from_corners_v1 (packed : T_packed_stages)
    (term : T_terminal) : T_count_from_corners := by
  unfold T_count_from_corners
  intro X Q Φ A j P N c hp hn cp cn
  have down : ∀ x y : PWRecState, A j x → (∀ i, y i ≤ x i) → A j y :=
    (term.2.2.2.2.2.1 j).2
  refine count_bounds (L := boxes P) (R := boxes N) (A := A j) ?_ ?_ ?_ cp cn
  · intro x hx
    cases j with
    | zero =>
      change (Q^[4+1] X) x at hx
      rw [Function.iterate_succ_apply'] at hx
      exact hx.1
    | succ k =>
      change (Φ^[k+1] (Q^[5] X)) x at hx
      rw [Function.iterate_succ_apply'] at hx
      exact hx.1.1
  · rintro x ⟨b, hb, h⟩
    obtain ⟨⟨y, hy, rfl⟩, yes⟩ := hp b hb
    exact down y x ((packed j y hy).2.mpr yes) (under_corner x y hy h)
  · rintro x ⟨b, hb, h⟩
    obtain ⟨⟨y, hy, rfl⟩, no⟩ := hn b hb
    have hxy := under_corner x y hy h
    refine ⟨fun i => Nat.le_trans (hxy i) (hy i), fun hx => no ?_⟩
    rw [← pack_mirror y hy]
    apply (packed j (mirror y) (fun _ => Nat.sub_le _ _)).2.mp
    exact down (mirror x) (mirror y) hx (fun i => Nat.sub_le_sub_left (hxy i) 4)

end ProtectiveWithdrawal.Cards
