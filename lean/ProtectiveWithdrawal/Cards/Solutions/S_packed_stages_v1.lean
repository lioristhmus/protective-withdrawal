module

public import ProtectiveWithdrawal.Cards.Theorems.T_terminal
public import ProtectiveWithdrawal.Cards.Theorems.T_pack_proof
public import ProtectiveWithdrawal.Cards.Theorems.T_packed_stages
import Mathlib.Order.MinMax

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private abbrev LoadSet := PWRecState → Prop

private def cube (x : PWRecState) : Prop := ∀ i, x i ≤ 4

private def quietPre (S : LoadSet) (x : PWRecState) : Prop :=
  cube x ∧ ∃ e, S (PWRecStep x e)

private def fullPre (S : LoadSet) (x : PWRecState) : Prop :=
  quietPre S x ∧ ∀ f ∈ PWOutside 7 2, ∃ u : List (PWReader 7),
    u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧ S ((f :: u).foldl PWRecStep x)

private def incl (S T : LoadSet) : Prop := ∀ x, S x → T x
private def warm (n : ℕ) := quietPre^[n] cube
private def stage (j : ℕ) := fullPre^[j] (warm 5)

private lemma warm_succ (n : ℕ) : warm (n+1) = quietPre (warm n) :=
  Function.iterate_succ_apply' quietPre n cube

private lemma stage_succ (j : ℕ) : stage (j+1) = fullPre (stage j) :=
  Function.iterate_succ_apply' fullPre j (warm 5)

-- Propagate a property of a set through all iterations of an operator.
private lemma propagate (P : LoadSet → Prop) (F : LoadSet → LoadSet)
    (h : ∀ S, P S → P (F S)) {S : LoadSet} (hs : P S) (n : ℕ) :
    P (F^[n] S) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih

private lemma warm_bound (n : ℕ) : incl (warm n) cube := by
  cases n with
  | zero => exact fun _ hx => hx
  | succ n =>
    rw [warm_succ]
    exact fun _ hx => hx.1

private lemma stage_warm (term : T_terminal) (j : ℕ) : incl (stage j) (warm 5) := by
  have dec : ∀ i, incl (stage (i+1)) (stage i) :=
    fun i => (term.2.2.2.2.2.1 i).1
  induction j with
  | zero => exact fun _ hx => hx
  | succ j ih => exact fun x hx => ih x (dec j x hx)

private lemma stage_bound (term : T_terminal) (j : ℕ) : incl (stage j) cube :=
  fun x hx => warm_bound 5 x (stage_warm term j x hx)

-- Downward closure and the two symmetries follow from one comparison.
-- A reader at i in y has no greater load than the reader at r i in x.
private abbrev Move := PWReader 7 → PWReader 7

private def stable (r : Move) (S : LoadSet) : Prop :=
  ∀ x y : PWRecState, S x → (∀ i, y i ≤ x (r i)) → S y

private def matchesParity (r p : Move) : Prop :=
  ∀ e i, PWDist (p e) i % 2 = PWDist e (r i) % 2

private lemma move_step {r p : Move} (hp : matchesParity r p)
    {x y : PWRecState} (h : ∀ i, y i ≤ x (r i)) (e : PWReader 7) :
    ∀ i, PWRecStep y (p e) i ≤ PWRecStep x e (r i) := by
  intro i
  have hi := h i
  unfold PWRecStep
  rw [hp e i]
  split <;> omega

private lemma move_word {r p : Move} (hp : matchesParity r p)
    (u : List (PWReader 7)) {x y : PWRecState} (h : ∀ i, y i ≤ x (r i))
    (hs : PWRecSafe x u 6) :
    PWRecSafe y (u.map p) 6 ∧
      ∀ i, (u.map p).foldl PWRecStep y i ≤ u.foldl PWRecStep x (r i) := by
  induction u generalizing x y with
  | nil =>
    rw [PWRecSafe] at hs
    exact ⟨fun i => Nat.le_trans (h i) (hs _), h⟩
  | cons e u ih =>
    rw [PWRecSafe] at hs
    obtain ⟨hb, ht⟩ := ih (move_step hp h e) hs.2
    exact ⟨⟨fun i => Nat.le_trans (h i) (hs.1 _), hb⟩, ht⟩

private lemma move_quiet {r p : Move} (hp : matchesParity r p)
    (S : LoadSet) (hs : stable r S) : stable r (quietPre S) := by
  rintro x y ⟨b, e, he⟩ h
  exact ⟨fun i => Nat.le_trans (h i) (b _), p e, hs _ _ he (move_step hp h e)⟩

private lemma move_warm {r p : Move} (hp : matchesParity r p)
    (n : ℕ) : stable r (warm n) :=
  propagate (stable r) quietPre (move_quiet hp) (S := cube)
    (fun _ _ b h i => Nat.le_trans (h i) (b _)) n

private lemma move_stage {r p : Move} (hp : matchesParity r p)
    (hf : ∀ f ∈ PWOutside 7 2, ∃ g ∈ PWOutside 7 2, p g = f)
    (j : ℕ) : stable r (stage j) := by
  refine propagate (stable r) fullPre ?_ (move_warm hp 5) j
  intro S hs x y hx h
  refine ⟨move_quiet hp S hs x y hx.1 h, ?_⟩
  intro f hmem
  obtain ⟨g, hg, rfl⟩ := hf f hmem
  obtain ⟨u, hu, hb, ht⟩ := hx.2 g hg
  obtain ⟨hsafe, hcomp⟩ := move_word hp (g :: u) h hb
  exact ⟨u.map p, (List.length_map p).trans hu, hsafe, hs _ _ ht hcomp⟩

private lemma down_stage (j : ℕ) : stable id (stage j) :=
  move_stage (p := id) (fun _ _ => rfl) (fun f hf => ⟨f, hf, rfl⟩) j

-- The arithmetic of the two coordinate permutations, as in the arena proof.
-- A segment of consecutive base-32 fields, with a possible higher part.
private def fields {n : ℕ} (x : Fin n → ℕ) (z : ℕ) : ℕ :=
  Fin.foldr n (fun i a => x i + 32 * a) z

private lemma fields_cons {n : ℕ} (x : Fin (n+1) → ℕ) (z : ℕ) :
    fields x z = x 0 + 32 * fields (fun i : Fin n => x i.succ) z := by
  unfold fields
  rw [Fin.foldr_succ]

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

private lemma rotate_stage (j : ℕ) : stable rot (stage j) := by
  refine move_stage (p := fun e => PWAt 7 (e.val + 10)) ?_ ?_ j
  · unfold matchesParity
    decide +kernel
  · decide +kernel

private lemma reflect_stage (j : ℕ) : stable rev (stage j) := by
  refine move_stage (p := fun e => PWAt 7 (18 - e.val)) ?_ ?_ j
  · unfold matchesParity
    decide +kernel
  · decide +kernel

private lemma bump_mem (e : PWReader 7) : PWBump e ∈ PWBumps :=
  List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩

private lemma step_mono {x y : PWRecState} (h : ∀ i, y i ≤ x i) (e : PWReader 7) :
    ∀ i, PWRecStep y e i ≤ PWRecStep x e i :=
  move_step (r := id) (p := id) (fun _ _ => rfl) h e

private lemma start_bound {x : PWRecState} {u : List (PWReader 7)}
    (hs : PWRecSafe x u 6) : ∀ i, x i ≤ 6 := by
  cases u with
  | nil => exact hs
  | cons e u => exact hs.1

private lemma within {x : PWRecState} {c : ℕ} (pack : T_pack_proof)
    (hc : c ≤ 8) (hx : ∀ i, x i ≤ c) : PWPackedWithin (PWPack x) c = true :=
  (pack.2.2.1 x (fun i => Nat.le_trans (hx i) hc) c hc).mpr hx

private lemma step_bound {x : PWRecState} {c : ℕ} (h : ∀ i, x i ≤ c) (e : PWReader 7) :
    ∀ i, PWRecStep x e i ≤ c + 2 := by
  intro i
  have hi := h i
  unfold PWRecStep
  split <;> omega

private lemma bump_cases {b : ℕ} (h : b ∈ PWBumps) : ∃ e, PWBump e = b := by
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
  exact ⟨e, rfl⟩

private lemma quiet_exact (pack : T_pack_proof) (n : ℕ) (x : PWRecState)
    (hx : ∀ i, x i ≤ 8) :
    (PWPackedWithin (PWPack x) 4 = true ∧ PWLive n (PWPack x) = true) ↔ warm n x := by
  rw [pack.2.2.1 x hx 4 (by decide)]
  induction n generalizing x with
  | zero => exact ⟨And.left, fun h => ⟨h, rfl⟩⟩
  | succ n ih =>
    rw [warm_succ, PWLive, List.any_eq_true]
    have link (h : cube x) (e : PWReader 7) :
        (PWPackedWithin (PWPackedStep (PWPack x) (PWBump e)) 4 &&
          PWLive n (PWPackedStep (PWPack x) (PWBump e))) = true ↔
          warm n (PWRecStep x e) := by
      have hb : ∀ i, x i ≤ 6 := fun i => Nat.le_trans (h i) (by decide)
      rw [pack.2.1 x hb e, Bool.and_eq_true,
        pack.2.2.1 _ (step_bound hb e) 4 (by decide)]
      exact ih _ (step_bound hb e)
    constructor
    · rintro ⟨h, b, hb, hl⟩
      obtain ⟨e, rfl⟩ := bump_cases hb
      exact ⟨h, e, (link h e).mp hl⟩
    · rintro ⟨h, e, he⟩
      exact ⟨h, PWBump e, bump_mem e, (link h e).mpr he⟩

private lemma live_iff (pack : T_pack_proof) (x : PWRecState) (hx : cube x) :
    warm 5 x ↔ PWLive 5 (PWPack x) = true := by
  have h8 : ∀ i, x i ≤ 8 := fun i => Nat.le_trans (hx i) (by decide)
  have h := quiet_exact pack 5 x h8
  exact ⟨fun hw => (h.mpr hw).2, fun hl => h.mp ⟨within pack (by decide) hx, hl⟩⟩

private lemma play_cons (pack : T_pack_proof) {x : PWRecState} {e : PWReader 7}
    {u : List (PWReader 7)} (hs : PWRecSafe x (e :: u) 6) :
    PWPlay (PWPack x) (PWBump e :: u.map PWBump) =
      PWPlay (PWPack (PWRecStep x e)) (u.map PWBump) := by
  rw [PWRecSafe] at hs
  rw [PWPlay, pack.2.1 x hs.1 e, ite_eq_left (within pack (by decide) (start_bound hs.2))]

-- Replay a safe word from x and enumerate that same word from a smaller y.
-- Every intermediate load is tested against six, with four only at the end.
private lemma continuations (term : T_terminal) (pack : T_pack_proof) {j : ℕ}
    (u : List (PWReader 7)) (x y : PWRecState) (hs : PWRecSafe x u 6)
    (hy : ∀ i, y i ≤ x i) (hw' : stage j (u.foldl PWRecStep x)) :
    PWPlay (PWPack x) (u.map PWBump) = some (PWPack (u.foldl PWRecStep x)) ∧
    u.map PWBump ∈ PWPaths u.length (PWPack y) := by
  induction u generalizing x y with
  | nil =>
    have hb : ∀ i, x i ≤ 4 := stage_bound term j _ hw'
    have hsy := down_stage j x y hw' hy
    have live := (live_iff pack y (stage_bound term j y hsy)).mp (stage_warm term j y hsy)
    have hy4 := within pack (c := 4) (by decide) (fun i => Nat.le_trans (hy i) (hb i))
    rw [List.map_nil, List.length_nil, List.foldl_nil, PWPlay,
      ite_eq_left (within pack (by decide) hb), PWPaths, hy4, live]
    exact ⟨rfl, List.mem_cons_self⟩
  | cons e u ih =>
    have he := play_cons pack hs
    rw [PWRecSafe] at hs
    have hy6 : ∀ i, y i ≤ 6 := fun i => Nat.le_trans (hy i) (hs.1 i)
    have hstep := step_mono hy e
    have h6 : ∀ i, PWRecStep y e i ≤ 6 :=
      fun i => Nat.le_trans (hstep i) (start_bound hs.2 i)
    obtain ⟨ha, hb⟩ := ih _ _ hs.2 hstep hw'
    rw [List.map_cons, he, List.foldl_cons, List.length_cons, PWPaths]
    refine ⟨ha, List.mem_flatMap.mpr ⟨PWBump e, bump_mem e, ?_⟩⟩
    dsimp only
    rw [pack.2.1 y hy6 e, ite_eq_left (within pack (by decide) h6)]
    exact List.mem_map.mpr ⟨_, hb, rfl⟩

private lemma selected (pack : T_pack_proof) {u : List (PWReader 7)}
    (len : u.length = 4)
    (paths : u.map PWBump ∈ PWPaths u.length (PWPack (PWRecStep 0 4))) :
    u.map PWBump ∈ PWTails := by
  have hz : PWPack (PWRecStep 0 4) = PWPackedStep 0 (PWBump 4) :=
    (pack.2.1 0 (fun _ => Nat.zero_le _) 4).symm.trans
      (congrArg (fun z => PWPackedStep z (PWBump 4)) pack.1)
  have eq : PWPaths u.length (PWPack (PWRecStep 0 4)) = PWTails :=
    congrArg₂ PWPaths len hz
  exact Eq.mp (congrArg (fun l => u.map PWBump ∈ l) eq) paths

-- Every retained word consists of holder adjustments, with the right length.
private lemma decode_paths (n z : ℕ) (w : List ℕ) (hw : w ∈ PWPaths n z) :
    ∃ u : List (PWReader 7), u.length = n ∧ u.map PWBump = w := by
  induction n generalizing z w with
  | zero =>
    rw [PWPaths] at hw
    split at hw
    · exact ⟨[], rfl, (List.mem_singleton.mp hw).symm⟩
    · exact False.elim (List.not_mem_nil hw)
  | succ n ih =>
    rw [PWPaths, List.mem_flatMap] at hw
    obtain ⟨b, hb, hv⟩ := hw
    obtain ⟨e, rfl⟩ := bump_cases hb
    dsimp only at hv
    split at hv
    · obtain ⟨v, hp, rfl⟩ := List.mem_map.mp hv
      obtain ⟨u, hu, rfl⟩ := ih _ _ hp
      exact ⟨e :: u, congrArg Nat.succ hu, rfl⟩
    · exact False.elim (List.not_mem_nil hv)

-- Replay checks all prefix bounds and the stronger endpoint bound.
private lemma replay (pack : T_pack_proof) (u : List (PWReader 7))
    (x : PWRecState) (hx : ∀ i, x i ≤ 6) {y : ℕ}
    (h : PWPlay (PWPack x) (u.map PWBump) = some y) :
    PWRecSafe x u 6 ∧ cube (u.foldl PWRecStep x) ∧ PWPack (u.foldl PWRecStep x) = y := by
  induction u generalizing x with
  | nil =>
    have h8 : ∀ i, x i ≤ 8 := fun i => Nat.le_trans (hx i) (by decide)
    rw [List.map_nil, PWPlay] at h
    split at h
    · rename_i hb
      exact ⟨hx, (pack.2.2.1 x h8 4 (by decide)).mp hb, Option.some.inj h⟩
    · contradiction
  | cons e u ih =>
    rw [List.map_cons, PWPlay, pack.2.1 x hx e] at h
    split at h
    · rename_i hb
      have h6 := (pack.2.2.1 _ (step_bound hx e) 6 (by decide)).mp hb
      obtain ⟨hs, ht⟩ := ih _ h6 h
      exact ⟨⟨hx, hs⟩, ht⟩
    · contradiction

private def response (j : ℕ) (x : PWRecState) (f : PWReader 7) : Prop :=
  ∃ u : List (PWReader 7), u.length = 4 ∧ PWRecSafe x (f :: u) 6 ∧
    stage j ((f :: u).foldl PWRecStep x)

private def packedResponse (j z : ℕ) : Prop :=
  ∃ w ∈ PWTails, ∃ y, PWPlay z (PWBump 4 :: w) = some y ∧ PWLevel j (PWOrbit y)

private def orbitTest (j : ℕ) : Prop :=
  ∀ x, cube x → (stage j x ↔ PWLevel j (PWOrbit (PWPack x)))

private lemma response_four (term : T_terminal) (pack : T_pack_proof)
    {j : ℕ} (ih : orbitTest j) (x : PWRecState) (hx : cube x) :
    response j x 4 ↔ packedResponse j (PWPack x) := by
  constructor
  · rintro ⟨u, len, hs, hlast⟩
    have he := play_cons pack hs
    have h0 : ∀ i, (0 : PWRecState) i ≤ x i := fun _ => Nat.zero_le _
    obtain ⟨play, paths⟩ := continuations term pack (j := j) u (PWRecStep x 4)
      (PWRecStep 0 4) hs.2 (step_mono h0 4) hlast
    let z := u.foldl PWRecStep (PWRecStep x 4)
    exact ⟨u.map PWBump, selected pack len paths, PWPack z, he.trans play,
      (ih z (stage_bound term j z hlast)).mp hlast⟩
  · rintro ⟨w, hw, y, hp, hy⟩
    obtain ⟨u, len, rfl⟩ := decode_paths 4 (PWPackedStep 0 (PWBump 4)) w hw
    have h6 : ∀ i, x i ≤ 6 := fun i => Nat.le_trans (hx i) (by decide)
    obtain ⟨hs, ht, he⟩ := replay pack (4 :: u) x h6 (y := y) hp
    rw [← he] at hy
    exact ⟨u, len, hs, (ih _ ht).mpr hy⟩

private lemma quiet_step (term : T_terminal) (pack : T_pack_proof)
    {j : ℕ} (ih : orbitTest j) (x : PWRecState) (hx : cube x) :
    quietPre (stage j) x ↔ ∃ b ∈ PWBumps,
      PWPackedWithin (PWPackedStep (PWPack x) b) 4 = true ∧
      PWLevel j (PWOrbit (PWPackedStep (PWPack x) b)) := by
  have h6 : ∀ i, x i ≤ 6 := fun i => Nat.le_trans (hx i) (by decide)
  constructor
  · rintro ⟨_, e, he⟩
    have hb := stage_bound term j _ he
    refine ⟨PWBump e, bump_mem e, ?_⟩
    rw [pack.2.1 x h6 e]
    exact ⟨within pack (by decide) hb, (ih _ hb).mp he⟩
  · rintro ⟨b, hb, hs, ht⟩
    obtain ⟨e, rfl⟩ := bump_cases hb
    rw [pack.2.1 x h6 e] at hs ht
    have hy := (pack.2.2.1 _ (step_bound h6 e) 4 (by decide)).mp hs
    exact ⟨hx, e, (ih _ hy).mpr ht⟩

-- Rotate the entire word including the forced holder. Three rotations
-- restore all coordinates, so the inverse also preserves responses.
private def shift (x : PWRecState) : PWRecState := fun i => x (rot i)
private def mirror (x : PWRecState) : PWRecState := fun i => x (rev i)
private def shiftHolder (e : PWReader 7) := PWAt 7 (e.val + 10)

private lemma shift_three (x : PWRecState) : shift (shift (shift x)) = x := by
  have h : ∀ i, rot (rot (rot i)) = i := by decide +kernel
  funext i
  exact congrArg x (h i)

private lemma shift_iff (j : ℕ) (x : PWRecState) : stage j x ↔ stage j (shift x) := by
  have s (y : PWRecState) (h : stage j y) : stage j (shift y) :=
    rotate_stage j y _ h (fun _ => Nat.le_refl _)
  refine ⟨s x, fun h => ?_⟩
  have hs := s _ (s _ h)
  rw [shift_three] at hs
  exact hs

private lemma mirror_iff (j : ℕ) (x : PWRecState) : stage j x ↔ stage j (mirror x) := by
  have s (y : PWRecState) (h : stage j y) : stage j (mirror y) :=
    reflect_stage j y _ h (fun _ => Nat.le_refl _)
  have h : ∀ i, rev (rev i) = i := by decide +kernel
  have hinv : mirror (mirror x) = x := funext fun i => congrArg x (h i)
  refine ⟨s x, fun hx => ?_⟩
  have hs := s _ hx
  rw [hinv] at hs
  exact hs

private lemma shift_response {j : ℕ} {x : PWRecState} {f : PWReader 7}
    (h : response j x f) : response j (shift x) (shiftHolder f) := by
  have hp : matchesParity rot shiftHolder := by
    unfold matchesParity
    decide +kernel
  obtain ⟨u, len, hs, ht⟩ := h
  have hle : ∀ i, shift x i ≤ x (rot i) := fun _ => Nat.le_refl _
  obtain ⟨ha, hb⟩ := move_word hp (f :: u) hle hs
  exact ⟨u.map shiftHolder, (List.length_map shiftHolder).trans len, ha,
    rotate_stage j _ _ ht hb⟩

private lemma unrotate {j : ℕ} {x : PWRecState}
    (a : response j x 4) (b : response j (shift x) 4)
    (c : response j (shift (shift x)) 4) :
    ∀ f ∈ PWOutside 7 2, response j x f := by
  have outside : ∀ f ∈ PWOutside 7 2, f = 4 ∨ f = 9 ∨ f = 14 := by decide +kernel
  have h9 := shift_response (shift_response b)
  have h14 := shift_response c
  rw [shift_three] at h9 h14
  intro f hf
  rcases outside f hf with rfl | rfl | rfl
  · exact a
  · exact h9
  · exact h14

private lemma three_inputs (P : ℕ → Prop) (a b c : ℕ) :
    (∀ z ∈ [a, b, c], P z) ↔ P a ∧ P b ∧ P c := by
  simp

private lemma forced_tests (term : T_terminal) (pack : T_pack_proof)
    {j : ℕ} (ih : orbitTest j) (x : PWRecState) (hx : cube x) :
    (∀ f ∈ PWOutside 7 2, response j x f) ↔
    ∀ q ∈ [PWPack x, PWSpin (PWPack x), PWSpin (PWSpin (PWPack x))],
      packedResponse j q := by
  have hs : cube (shift x) := fun i => hx (rot i)
  have ht : cube (shift (shift x)) := fun i => hs (rot i)
  have eq : PWSpin (PWPack x) = PWPack (shift x) := spin_pack x hx
  have eq' : PWSpin (PWPack (shift x)) = PWPack (shift (shift x)) := spin_pack _ hs
  rw [eq, eq', three_inputs, ← response_four term pack ih x hx,
    ← response_four term pack ih _ hs, ← response_four term pack ih _ ht]
  constructor
  · intro h
    exact ⟨h 4 (by decide +kernel), shift_response (h 9 (by decide +kernel)),
      shift_response (shift_response (h 14 (by decide +kernel)))⟩
  · exact fun h => unrotate h.1 h.2.1 h.2.2

private def directTest (j : ℕ) : Prop :=
  ∀ x, cube x → (stage j x ↔ PWLevel j (PWPack x))

private lemma next_direct (term : T_terminal) (pack : T_pack_proof)
    {j : ℕ} (ih : orbitTest j) : directTest (j + 1) := by
  intro x hx
  rw [PWLevel]
  constructor
  · intro h
    have hw := stage_warm term (j+1) x h
    rw [stage_succ] at h
    exact ⟨(live_iff pack x hx).mp hw, (quiet_step term pack ih x hx).mp h.1,
      (forced_tests term pack ih x hx).mp h.2⟩
  · rintro ⟨_, hq, hf⟩
    rw [stage_succ]
    exact ⟨(quiet_step term pack ih x hx).mpr hq, (forced_tests term pack ih x hx).mpr hf⟩

-- A minimum of finitely many equivalent tests selects one of them.
private lemma test_min {P : ℕ → Prop} {a b : ℕ} (ha : P a) (hb : P b) :
    P (min a b) := by
  rcases min_choice a b with h | h
  · rw [h]
    exact ha
  · rw [h]
    exact hb

private lemma orbit_exact {j : ℕ} (h : directTest j) : orbitTest j := by
  intro x hx
  let P := fun z => stage j x ↔ PWLevel j z
  let s (z : ℕ) := min z (min (PWSpin z) (PWSpin (PWSpin z)))
  have rotations (y : PWRecState) (hy : cube y) (e : stage j x ↔ stage j y) :
      P (s (PWPack y)) := by
    have hs : cube (shift y) := fun i => hy (rot i)
    have ht : cube (shift (shift y)) := fun i => hs (rot i)
    have es := e.trans (shift_iff j y)
    have et := es.trans (shift_iff j (shift y))
    have eq : PWSpin (PWPack y) = PWPack (shift y) := spin_pack y hy
    have eq' : PWSpin (PWPack (shift y)) = PWPack (shift (shift y)) := spin_pack _ hs
    unfold s
    rw [eq, eq']
    exact test_min (P := P) (e.trans (h _ hy))
      (test_min (P := P) (es.trans (h _ hs)) (et.trans (h _ ht)))
  have eq : PWFlip (PWPack x) = PWPack (mirror x) := flip_pack x hx
  change P (min (s (PWPack x)) (s (PWFlip (PWPack x))))
  rw [eq]
  exact test_min (P := P) (rotations x hx Iff.rfl)
    (rotations (mirror x) (fun i => hx (rev i)) (mirror_iff j x))

/-- Induct on the full rounds. Recheck the continuation at its actual
start and carry the endpoint test across the six symmetries. -/
theorem S_packed_stages_v1 (term : T_terminal) (pack : T_pack_proof) :
    T_packed_stages := by
  have direct (j : ℕ) : directTest j := by
    induction j with
    | zero => exact live_iff pack
    | succ j ih => exact next_direct term pack (orbit_exact ih)
  exact fun j x hx => ⟨direct j x hx, orbit_exact (direct j) x hx⟩

end ProtectiveWithdrawal.Cards
