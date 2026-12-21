module

public import ProtectiveWithdrawal.Cards.Theorems.T_terminal
public import ProtectiveWithdrawal.Cards.Theorems.T_pack_proof
public import ProtectiveWithdrawal.Cards.Theorems.T_depth_barrier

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

private lemma quiet_safe (x : PWRecState) (hx : cube x) (e : PWReader 7) :
    PWRecSafe x [e] 6 := by
  refine ⟨fun i => Nat.le_trans (hx i) (by decide), ?_⟩
  intro i
  have h := hx i
  unfold PWRecStep
  split <;> omega

private lemma quiet_mono {S T : LoadSet} (h : incl S T) :
    incl (quietPre S) (quietPre T) := by
  rintro x ⟨b, e, he⟩
  exact ⟨b, e, h _ he⟩

private lemma full_mono {S T : LoadSet} (h : incl S T) :
    incl (fullPre S) (fullPre T) := by
  intro x hx
  refine ⟨quiet_mono h x hx.1, ?_⟩
  intro f hf
  obtain ⟨u, hu, hs, ht⟩ := hx.2 f hf
  exact ⟨u, hu, hs, h _ ht⟩

-- Propagate a property of a set through all iterations of an operator.
private lemma propagate (P : LoadSet → Prop) (F : LoadSet → LoadSet)
    (h : ∀ S, P S → P (F S)) {S : LoadSet} (hs : P S) (n : ℕ) :
    P (F^[n] S) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih

private lemma preserve (W : LoadSet) (hw : PWRecGame W) :
    incl W cube ∧ (∀ S, incl W S → incl W (fullPre S)) ∧
    (∀ n, incl W (warm n)) ∧ ∀ j, incl W (stage j) := by
  have b : incl W cube := fun x hx => (hw.2 x hx).1
  have f (S : LoadSet) (h : incl W S) : incl W (fullPre S) := by
    intro x hx
    obtain ⟨hb, he, hf⟩ := hw.2 x hx
    exact full_mono h x ⟨⟨hb, he⟩, hf⟩
  have q (n : ℕ) : incl W (warm n) :=
    propagate (incl W) quietPre (fun S h x hx => (f S h x hx).1) b n
  exact ⟨b, f, q, propagate (incl W) fullPre f (q 5)⟩

private lemma warm_dec (n : ℕ) : incl (warm (n+1)) (warm n) := by
  rw [warm_succ]
  exact propagate (fun S => incl (quietPre S) S) quietPre
    (fun _ h => quiet_mono h) (S := cube) (fun _ hx => hx.1) n

-- A sixth quiet round gives inclusion in the fifth, without using equality.
private lemma stage_dec (j : ℕ) : incl (stage (j+1)) (stage j) := by
  have h := warm_dec 5
  rw [warm_succ] at h
  rw [stage_succ]
  exact propagate (fun S => incl (fullPre S) S) fullPre
    (fun _ hs => full_mono hs) (S := warm 5) (fun x hx => h x hx.1) j

private lemma warm_bound (n : ℕ) : incl (warm n) cube := by
  cases n with
  | zero => exact fun _ hx => hx
  | succ n =>
    rw [warm_succ]
    exact fun _ hx => hx.1

private lemma stage_warm (j : ℕ) : incl (stage j) (warm 5) := by
  induction j with
  | zero => exact fun _ hx => hx
  | succ j ih => exact fun x hx => ih x (stage_dec j x hx)

private lemma stage_bound (j : ℕ) : incl (stage j) cube :=
  fun x hx => warm_bound 5 x (stage_warm j x hx)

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

private lemma quiet (pack : T_pack_proof) (n : ℕ) (x : PWRecState)
    (hx : warm n x) : PWLive n (PWPack x) = true := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [warm_succ] at hx
    obtain ⟨bound, e, he⟩ := hx
    have hx6 : ∀ i, x i ≤ 6 := fun i => Nat.le_trans (bound i) (by decide)
    rw [PWLive, List.any_eq_true]
    refine ⟨PWBump e, bump_mem e, ?_⟩
    dsimp only
    rw [pack.2.1 x hx6 e, Bool.and_eq_true]
    exact ⟨within pack (c := 4) (by decide) (warm_bound n _ he), ih _ he⟩

private lemma play_cons (pack : T_pack_proof) {x : PWRecState} {e : PWReader 7}
    {u : List (PWReader 7)} (hs : PWRecSafe x (e :: u) 6) :
    PWPlay (PWPack x) (PWBump e :: u.map PWBump) =
      PWPlay (PWPack (PWRecStep x e)) (u.map PWBump) := by
  rw [PWRecSafe] at hs
  rw [PWPlay, pack.2.1 x hs.1 e, ite_eq_left (within pack (by decide) (start_bound hs.2))]

-- Replay a safe word from x and enumerate that same word from a smaller y.
-- Every intermediate load is tested against six, with four only at the end.
private lemma continuations (pack : T_pack_proof) {j : ℕ}
    (u : List (PWReader 7)) (x y : PWRecState) (hs : PWRecSafe x u 6)
    (hy : ∀ i, y i ≤ x i) (hw' : stage j (u.foldl PWRecStep x)) :
    PWPlay (PWPack x) (u.map PWBump) = some (PWPack (u.foldl PWRecStep x)) ∧
    u.map PWBump ∈ PWPaths u.length (PWPack y) := by
  induction u generalizing x y with
  | nil =>
    have hb : ∀ i, x i ≤ 4 := stage_bound j _ hw'
    have live := quiet pack 5 y (stage_warm j y (down_stage j x y hw' hy))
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

private def family (j z : ℕ) : Prop :=
  ∃ x, stage j x ∧ z = PWPack x

private lemma family_induct (j : ℕ) {P : ℕ → Prop}
    (f : ∀ x, stage j x → P (PWPack x)) :
    ∀ z, family j z → P z := by
  intro z hz
  exact Exists.elim hz fun x hx => Eq.mpr (congrArg P hx.2) (f x hx.1)

private lemma family_stable (pack : T_pack_proof) (j : ℕ) :
    ∀ z, family j z →
    family j (PWSpin z) ∧ family j (PWFlip z) ∧ PWLive 5 z = true := by
  refine family_induct j ?_
  intro x hx
  have h := stage_bound j x hx
  exact ⟨⟨fun i => x (rot i), rotate_stage j x _ hx (fun _ => Nat.le_refl _), spin_pack x h⟩,
    ⟨fun i => x (rev i), reflect_stage j x _ hx (fun _ => Nat.le_refl _), flip_pack x h⟩,
    quiet pack 5 x (stage_warm j x hx)⟩

private lemma family_quiet (pack : T_pack_proof) (j : ℕ) (x : PWRecState)
    (hx : quietPre (stage j) x) :
    ∃ b ∈ PWBumps, PWPackedWithin (PWPackedStep (PWPack x) b) 4 = true ∧
      family j (PWPackedStep (PWPack x) b) := by
  obtain ⟨bound, e, he⟩ := hx
  have hx6 : ∀ i, x i ≤ 6 := fun i => Nat.le_trans (bound i) (by decide)
  have step := pack.2.1 x hx6 e
  have cap := within pack (c := 4) (by decide) (stage_bound j _ he)
  exact ⟨PWBump e, bump_mem e, (congrArg (fun z => PWPackedWithin z 4) step).trans cap,
    PWRecStep x e, he, step⟩

private lemma family_forced (pack : T_pack_proof) (j : ℕ) (x : PWRecState)
    (hx : fullPre (stage j) x) :
    ∃ w ∈ PWTails, ∃ y, PWPlay (PWPack x) (PWBump 4 :: w) = some y ∧ family j y := by
  obtain ⟨u, len, hs, hlast⟩ := hx.2 4 (by decide +kernel)
  have he := play_cons pack hs
  have h0 : ∀ i, (0 : PWRecState) i ≤ x i := fun _ => Nat.zero_le _
  obtain ⟨play, paths⟩ :=
    continuations pack (j := j) u (PWRecStep x 4) (PWRecStep 0 4) hs.2 (step_mono h0 4) hlast
  let z := u.foldl PWRecStep (PWRecStep x 4)
  exact ⟨u.map PWBump, selected pack len paths, PWPack z, he.trans play, z, hlast, rfl⟩

private lemma family_step (pack : T_pack_proof) (j : ℕ) :
    ∀ z, family (j+1) z →
    (∃ b ∈ PWBumps, PWPackedWithin (PWPackedStep z b) 4 = true ∧
      family j (PWPackedStep z b)) ∧
    ∃ w ∈ PWTails, ∃ y, PWPlay z (PWBump 4 :: w) = some y ∧ family j y := by
  refine family_induct (j+1) ?_
  intro x hx
  rw [stage_succ] at hx
  exact ⟨family_quiet pack j x hx.1, family_forced pack j x hx⟩

/-- Map each actual iterate to its packed image. Its two successor
conditions lower the stage by one, and downward closure makes zero
a witness to any nonempty stage. -/
theorem S_terminal_v1 (pack : T_pack_proof) (barrier : T_depth_barrier) :
    T_terminal := by
  have noneLeft : ¬ family 12 0 :=
    barrier family (family_stable pack) (family_step pack)
  refine ⟨quiet_safe, fun _ _ h => ⟨quiet_mono h, full_mono h⟩,
    fun _ _ hx => hx.1, preserve,
    fun n => ⟨warm_dec n, move_warm (r := id) (p := id) (fun _ _ => rfl) n⟩,
    fun j => ⟨stage_dec j, down_stage j⟩, ?_⟩
  intro x hx
  exact noneLeft ⟨0, down_stage 12 x 0 hx (fun _ => Nat.zero_le _), pack.1.symm⟩

end ProtectiveWithdrawal.Cards
