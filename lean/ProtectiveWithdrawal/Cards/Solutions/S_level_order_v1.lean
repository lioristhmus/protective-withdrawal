module

public import ProtectiveWithdrawal.Cards.Theorems.T_level_order
public import ProtectiveWithdrawal.Cards.Theorems.T_packed_stages
public import ProtectiveWithdrawal.Cards.Theorems.T_terminal
public import ProtectiveWithdrawal.Cards.Theorems.T_pack_proof
import Mathlib.Order.MinMax

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- Base-32 field identities as in the proof of packed stages.
private def fields {n : ℕ} (x : Fin n → ℕ) (z : ℕ) : ℕ :=
  Fin.foldr n (fun i a => x i + 32 * a) z

private lemma fields_cons {n : ℕ} (x : Fin (n+1) → ℕ) (z : ℕ) :
    fields x z = x 0 + 32 * fields (fun i : Fin n => x i.succ) z := by
  unfold fields
  rw [Fin.foldr_succ]

private lemma mask_head (u v : ℕ) :
    (u &&& (7 + 32 * v)) = (u % 32) % 8 + 32 * ((u / 32) &&& v) := by
  have hm (a b : ℕ) : (a &&& b) % 32 = (a % 32) &&& (b % 32) :=
    Nat.and_mod_two_pow (n := 5)
  have hd (a b : ℕ) : (a &&& b) / 32 = (a / 32) &&& (b / 32) :=
    Nat.and_div_two_pow (n := 5)
  refine (Nat.mod_add_div _ 32).symm.trans ?_
  rw [hm, hd, show (7 + 32 * v) % 32 = 7 by omega,
    show (7 + 32 * v) / 32 = v by omega,
    show ((u % 32) &&& 7) = (u % 32) % 8 from Nat.and_two_pow_sub_one_eq_mod _ 3]

private def low (n z : ℕ) : Fin n → ℕ := fun i => (z / 32 ^ i.val) % 32 % 8

private lemma mask (n z : ℕ) :
    (z &&& (7 * fields (fun _ : Fin n => 1) 0)) = fields (low n z) 0 := by
  induction n generalizing z with
  | zero => simp [fields]
  | succ n ih =>
    have e : (fun i : Fin n => low (n+1) z i.succ) = low n (z / 32) := by
      funext i
      rw [low, low, Fin.val_succ, Nat.pow_succ', Nat.div_div_eq_div_mul]
    rw [fields_cons, fields_cons (low (n+1) z), Nat.mul_add, Nat.mul_one,
      Nat.mul_left_comm 7 32, mask_head, e, ih]
    simp [low]

private def valid (z : ℕ) : Prop :=
  (z &&& (7 * PWOnes)) = z ∧ PWPackedWithin z 4 = true

private lemma decode (pack : T_pack_proof) (z : ℕ) (h : valid z) :
    ∃ x : PWRecState, (∀ i, x i ≤ 4) ∧ PWPack x = z := by
  have e : PWPack (low 15 z) = z := (mask 15 z).symm.trans h.1
  have eight (i : Fin 15) : low 15 z i ≤ 8 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
  refine ⟨low 15 z, (pack.2.2.1 _ eight 4 (by decide)).mp ?_, e⟩
  rw [e]
  exact h.2

private lemma fields_tail {n : ℕ} (x : Fin n → ℕ) (z : ℕ) :
    fields x z = fields x 0 + 32 ^ n * z := by
  induction n with
  | zero => simp [fields]
  | succ n ih =>
    rw [fields_cons, fields_cons x 0, ih (fun i : Fin n => x i.succ),
      Nat.pow_succ', Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

private lemma fields_bound {n : ℕ} (x : Fin n → ℕ) (hx : ∀ i, x i < 32) :
    fields x 0 < 32 ^ n := by
  induction n with
  | zero => simp [fields]
  | succ n ih =>
    have h := ih (fun i : Fin n => x i.succ) (fun i => hx i.succ)
    have h0 := hx 0
    rw [fields_cons, Nat.pow_succ']
    omega

private lemma read_field {n : ℕ} (x : Fin n → ℕ) (hx : ∀ i, x i < 32) (i : Fin n) :
    (fields x 0 / 32 ^ i.val) % 32 = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [fields_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.val_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hx 0)]
    · rw [Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (hx 0), Nat.zero_add]
      exact ih (fun i : Fin n => x i.succ) (fun i => hx i.succ) j

private def rot (i : PWReader 7) := PWAt 7 (i.val + 5)
private def rev (i : PWReader 7) := PWAt 7 (17 - i.val)

private lemma spin_parts (l h : ℕ) (hl : l < 2^25) :
    PWSpin (l + 2^25 * h) = h + 2^50 * l := by
  rw [PWSpin, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hl, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.mul_comm l]

private lemma spin_pack (x : PWRecState) (hx : ∀ i, x i ≤ 4) :
    PWSpin (PWPack x) = PWPack (fun i => x (rot i)) := by
  let l : Fin 5 → ℕ := fun i => x (PWAt 7 i.val)
  let h : Fin 10 → ℕ := fun i => x (PWAt 7 (i.val + 5))
  have hl : fields l 0 < 2 ^ 25 :=
    fields_bound l (fun i => Nat.lt_of_le_of_lt (hx _) (by decide))
  have hx1 : PWPack x = fields l (fields h 0) := by rfl
  have hx2 : PWPack (fun i => x (rot i)) = fields h (fields l 0) := by rfl
  exact (congrArg PWSpin (hx1.trans (fields_tail l (fields h 0)))).trans
    ((spin_parts _ _ hl).trans (hx2.trans (fields_tail h (fields l 0))).symm)

private lemma flip_pack (x : PWRecState) (hx : ∀ i, x i ≤ 4) :
    PWFlip (PWPack x) = PWPack (fun i => x (rev i)) := by
  let d : PWReader 7 → ℕ := fun i =>
    (PWPack x >>> (5 * ((17 - i.val) % 15))) &&& 31
  have hd : d = fun i => x (rev i) := by
    funext i
    change ((PWPack x >>> (5 * (rev i).val)) &&& (2^5 - 1)) = x (rev i)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    exact read_field x (fun j => Nat.lt_of_le_of_lt (hx j) (by decide)) (rev i)
  rw [← hd]
  rfl

private def shift (x : PWRecState) : PWRecState := fun i => x (rot i)
private def mirror (x : PWRecState) : PWRecState := fun i => x (rev i)

private def triple (x : PWRecState) :=
  min (PWPack x) (min (PWPack (shift x)) (PWPack (shift (shift x))))

private lemma triple_shift (x : PWRecState) : triple (shift x) = triple x := by
  have h : ∀ i, rot (rot (rot i)) = i := by decide +kernel
  have e : shift (shift (shift x)) = x := funext fun i => congrArg x (h i)
  unfold triple
  rw [e, ← min_assoc, min_comm _ (PWPack x)]

private lemma orbit_form (x : PWRecState) (hx : ∀ i, x i ≤ 4) :
    PWOrbit (PWPack x) = min (triple x) (triple (mirror x)) := by
  let s := fun z => min z (min (PWSpin z) (PWSpin (PWSpin z)))
  have aux (y : PWRecState) (hy : ∀ i, y i ≤ 4) : s (PWPack y) = triple y := by
    have e : PWSpin (PWPack y) = PWPack (shift y) := spin_pack y hy
    unfold s
    rw [e, spin_pack (shift y) (fun i => hy (rot i))]
    rfl
  have f : PWFlip (PWPack x) = PWPack (mirror x) := flip_pack x hx
  change min (s (PWPack x)) (s (PWFlip (PWPack x))) = _
  rw [f, aux x hx, aux (mirror x) (fun i => hx (rev i))]

-- The reflection conjugates a shift to the inverse shift. Hence the
-- two minima in the orbit formula are unchanged by rotating the input.
private lemma orbit_shift (x : PWRecState) (hx : ∀ i, x i ≤ 4) :
    PWOrbit (PWPack (shift x)) = PWOrbit (PWPack x) := by
  have h : ∀ i, rot (rev i) = rev (rot (rot i)) := by decide +kernel
  have e : mirror (shift x) = shift (shift (mirror x)) := funext fun i => congrArg x (h i)
  rw [orbit_form (shift x) (fun i => hx (rot i)), orbit_form x hx, e,
    triple_shift x, triple_shift, triple_shift]

private lemma orbit_mirror (x : PWRecState) (hx : ∀ i, x i ≤ 4) :
    PWOrbit (PWPack (mirror x)) = PWOrbit (PWPack x) := by
  have h : ∀ i, rev (rev i) = i := by decide +kernel
  have e : mirror (mirror x) = x := funext fun i => congrArg x (h i)
  rw [orbit_form (mirror x) (fun i => hx (rev i)), orbit_form x hx, e, min_comm]

private lemma six {P : ℕ → Prop} {a b c d e f t : ℕ}
    (h : t ∈ [a, b, c, d, e, f]) (ha : P a) (hb : P b) (hc : P c)
    (hd : P d) (he : P e) (hf : P f) : P t := by
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma sym_code (x : PWRecState) (hx : ∀ i, x i ≤ 4) (t : ℕ)
    (ht : t ∈ [PWPack x, PWSpin (PWPack x), PWSpin (PWSpin (PWPack x)),
      PWFlip (PWPack x), PWSpin (PWFlip (PWPack x)), PWSpin (PWSpin (PWFlip (PWPack x)))]) :
    ∃ y : PWRecState, (∀ i, y i ≤ 4) ∧ PWPack y = t ∧ PWOrbit (PWPack y) = PWOrbit (PWPack x) := by
  let P (q : ℕ) := ∃ y : PWRecState, (∀ i, y i ≤ 4) ∧ PWPack y = q ∧
    PWOrbit (PWPack y) = PWOrbit (PWPack x)
  have start : P (PWPack x) := ⟨x, hx, rfl, rfl⟩
  have other : P (PWFlip (PWPack x)) :=
    ⟨mirror x, fun i => hx (rev i), (flip_pack _ hx).symm, orbit_mirror x hx⟩
  have move {q : ℕ} (p : P q) : P (PWSpin q) := by
    obtain ⟨y, hy, rfl, he⟩ := p
    exact ⟨shift y, fun i => hy (rot i), (spin_pack _ hy).symm, (orbit_shift y hy).trans he⟩
  exact six (P := P) ht start (move start) (move (move start))
    other (move other) (move (move other))

/-- Decode the masked words, move the upper state within its orbit, and
apply downward closure in the original load coordinates. -/
theorem S_level_order_v1 (stages : T_packed_stages) (term : T_terminal)
    (pack : T_pack_proof) : T_level_order := by
  refine ⟨decode pack, ?_⟩
  intro j z b t hz hb ht ge lev
  obtain ⟨x, hx, rfl⟩ := decode pack z hz
  obtain ⟨y, hy, rfl⟩ := decode pack b hb
  obtain ⟨u, hu, rfl, he⟩ := sym_code x hx t ht
  rw [← he] at lev
  have le := (pack.2.2.2 u y (fun i => Nat.le_trans (hu i) (by decide))
    (fun i => Nat.le_trans (hy i) (by decide))).mp ge
  exact (stages j y hy).1.mp ((term.2.2.2.2.2.1 j).2 u y ((stages j u hu).2.mpr lev) le)

end ProtectiveWithdrawal.Cards
