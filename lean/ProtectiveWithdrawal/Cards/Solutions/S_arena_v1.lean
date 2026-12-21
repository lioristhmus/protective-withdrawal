module

public import ProtectiveWithdrawal.Cards.Theorems.T_arena
public import ProtectiveWithdrawal.Cards.Theorems.T_pack_proof

@[expose] public section

namespace ProtectiveWithdrawal.Cards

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

-- Transport a game by pulling reader coordinates back along r and
-- sending each holder forward along p. Only forced moves need preimages.
private def moved (r : PWReader 7 → PWReader 7) (W : PWRecState → Prop)
    (z : PWRecState) : Prop := ∃ x, W x ∧ z = fun i => x (r i)

private lemma transport (r p : PWReader 7 → PWReader 7)
    (hp : ∀ e i, PWDist (p e) i % 2 = PWDist e (r i) % 2)
    (hf : ∀ f ∈ PWOutside 7 2, ∃ g ∈ PWOutside 7 2, p g = f)
    {W : PWRecState → Prop} (hw : PWRecGame W) : PWRecGame (moved r W) := by
  let t : PWRecState → PWRecState := fun x i => x (r i)
  have step (x : PWRecState) (e : PWReader 7) :
      PWRecStep (t x) (p e) = t (PWRecStep x e) := by
    funext i
    simp only [t, PWRecStep, hp]
  have word (u : List (PWReader 7)) (x : PWRecState) (hs : PWRecSafe x u 6) :
      PWRecSafe (t x) (u.map p) 6 ∧
        (u.map p).foldl PWRecStep (t x) = t (u.foldl PWRecStep x) := by
    induction u generalizing x with
    | nil =>
      rw [PWRecSafe] at hs
      exact ⟨fun i => hs (r i), rfl⟩
    | cons e u ih =>
      rw [PWRecSafe] at hs
      rw [List.map_cons, PWRecSafe, List.foldl_cons, List.foldl_cons, step]
      obtain ⟨h1, h2⟩ := ih _ hs.2
      exact ⟨⟨fun i => hs.1 (r i), h1⟩, h2⟩
  refine ⟨⟨0, hw.1, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨bound, ⟨e, he⟩, forced⟩ := hw.2 x hx
  refine ⟨fun i => bound (r i), ⟨p e, PWRecStep x e, he, step x e⟩, ?_⟩
  intro f hf'
  obtain ⟨g, hg, rfl⟩ := hf f hf'
  obtain ⟨u, hu, hs, hu'⟩ := forced g hg
  obtain ⟨h1, h2⟩ := word (g :: u) x hs
  exact ⟨u.map p, (List.length_map p).trans hu, h1, _, hu', h2⟩

private lemma rotate_game {W : PWRecState → Prop} (hw : PWRecGame W) :
    PWRecGame (moved rot W) := by
  refine transport rot (fun e => PWAt 7 (e.val + 10)) ?_ ?_ hw
  · decide +kernel
  · decide +kernel

private lemma reflect_game {W : PWRecState → Prop} (hw : PWRecGame W) :
    PWRecGame (moved rev W) := by
  refine transport rev (fun e => PWAt 7 (18 - e.val)) ?_ ?_ hw
  · decide +kernel
  · decide +kernel

private lemma bump_mem (e : PWReader 7) : PWBump e ∈ PWBumps :=
  List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩

private lemma step_mono {x y : PWRecState} (h : ∀ i, y i ≤ x i) (e : PWReader 7) :
    ∀ i, PWRecStep y e i ≤ PWRecStep x e i := by
  intro i
  have hi := h i
  unfold PWRecStep
  split <;> omega

private lemma start_bound {x : PWRecState} {u : List (PWReader 7)}
    (hs : PWRecSafe x u 6) : ∀ i, x i ≤ 6 := by
  cases u with
  | nil => exact hs
  | cons e u => exact hs.1

private lemma within {x : PWRecState} {c : ℕ} (pack : T_pack_proof)
    (hc : c ≤ 8) (hx : ∀ i, x i ≤ c) : PWPackedWithin (PWPack x) c = true :=
  (pack.2.2.1 x (fun i => Nat.le_trans (hx i) hc) c hc).mpr hx

-- A smaller load can follow any finite quiet continuation of a game state.
private lemma quiet (pack : T_pack_proof) {W : PWRecState → Prop} (hw : PWRecGame W)
    (n : ℕ) (x y : PWRecState) (hx : W x) (hy : ∀ i, y i ≤ x i) :
    PWLive n (PWPack y) = true := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    obtain ⟨bound, ⟨e, he⟩, _⟩ := hw.2 x hx
    have hy6 : ∀ i, y i ≤ 6 := fun i =>
      Nat.le_trans (hy i) (Nat.le_trans (bound i) (by decide))
    have hs := step_mono hy e
    have hb := (hw.2 _ he).1
    rw [PWLive, List.any_eq_true]
    refine ⟨PWBump e, bump_mem e, ?_⟩
    dsimp only
    rw [pack.2.1 y hy6 e, Bool.and_eq_true]
    exact ⟨within pack (by decide) (fun i => Nat.le_trans (hs i) (hb i)),
      ih _ _ he hs⟩

private lemma play_cons (pack : T_pack_proof) {x : PWRecState} {e : PWReader 7}
    {u : List (PWReader 7)} (hs : PWRecSafe x (e :: u) 6) :
    PWPlay (PWPack x) (PWBump e :: u.map PWBump) =
      PWPlay (PWPack (PWRecStep x e)) (u.map PWBump) := by
  rw [PWRecSafe] at hs
  rw [PWPlay, pack.2.1 x hs.1 e, ite_eq_left (within pack (by decide) (start_bound hs.2))]

-- Replay a safe word from x and enumerate that same word from a smaller y.
-- Every intermediate load is tested against six, with four only at the end.
private lemma continuations (pack : T_pack_proof)
    {W : PWRecState → Prop} (hw : PWRecGame W)
    (u : List (PWReader 7)) (x y : PWRecState) (hs : PWRecSafe x u 6)
    (hy : ∀ i, y i ≤ x i) (hw' : W (u.foldl PWRecStep x)) :
    PWPlay (PWPack x) (u.map PWBump) = some (PWPack (u.foldl PWRecStep x)) ∧
    u.map PWBump ∈ PWPaths u.length (PWPack y) := by
  induction u generalizing x y with
  | nil =>
    have hb := (hw.2 x hw').1
    have hy4 := within pack (c := 4) (by decide) (fun i => Nat.le_trans (hy i) (hb i))
    rw [List.map_nil, List.length_nil, List.foldl_nil, PWPlay,
      ite_eq_left (within pack (by decide) hb), PWPaths, hy4, quiet pack hw 5 x y hw' hy]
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

-- Take the union over all games, so the two images again supply witnesses.
private def family (z : ℕ) : Prop :=
  ∃ W, PWRecGame W ∧ ∃ x, W x ∧ z = PWPack x

private lemma family_quiet (pack : T_pack_proof)
    {U : PWRecState → Prop} (hu : PWRecGame U) (x : PWRecState) (hx : U x) :
    ∃ b ∈ PWBumps, PWPackedWithin (PWPackedStep (PWPack x) b) 4 = true ∧
      family (PWPackedStep (PWPack x) b) := by
  obtain ⟨bound, ⟨e, he⟩, _⟩ := hu.2 x hx
  have hx6 : ∀ i, x i ≤ 6 := fun i => Nat.le_trans (bound i) (by decide)
  have step := pack.2.1 x hx6 e
  have cap := within pack (by decide) (hu.2 _ he).1
  exact ⟨PWBump e, bump_mem e, (congrArg (fun z => PWPackedWithin z 4) step).trans cap,
    U, hu, PWRecStep x e, he, step⟩

private lemma family_forced (pack : T_pack_proof)
    {U : PWRecState → Prop} (hu : PWRecGame U) (x : PWRecState) (hx : U x) :
    ∃ w ∈ PWTails, ∃ y, PWPlay (PWPack x) (PWBump 4 :: w) = some y ∧ family y := by
  obtain ⟨u, len, hs, hlast⟩ := (hu.2 x hx).2.2 4 (by decide +kernel)
  have he := play_cons pack hs
  have h0 : ∀ i, (0 : PWRecState) i ≤ x i := fun _ => Nat.zero_le _
  obtain ⟨play, paths⟩ :=
    continuations pack hu u (PWRecStep x 4) (PWRecStep 0 4) hs.2 (step_mono h0 4) hlast
  let z := u.foldl PWRecStep (PWRecStep x 4)
  exact ⟨u.map PWBump, selected pack len paths, PWPack z, he.trans play, U, hu, z, hlast, rfl⟩

private lemma family_moved {U : PWRecState → Prop} {x : PWRecState} (hx : U x)
    {r : PWReader 7 → PWReader 7} (hm : PWRecGame (moved r U))
    {z : ℕ} (hz : z = PWPack (fun i => x (r i))) : family z :=
  ⟨moved r U, hm, fun i => x (r i), ⟨x, hx, rfl⟩, hz⟩

private lemma family_induct {P : ℕ → Prop}
    (f : ∀ U, PWRecGame U → ∀ x, U x → P (PWPack x)) :
    ∀ z, family z → P z := by
  intro z hz
  exact Exists.elim hz fun U hu =>
    Exists.elim hu.2 fun x hx => Eq.mpr (congrArg P hx.2) (f U hu.1 x hx.1)

/-- Transport the game along the two symmetries and replay the forced
response from both its starting state and zero. -/
theorem S_arena_v1 (pack : T_pack_proof) : T_arena := by
  rintro ⟨W, hw⟩
  have h0 : family 0 := ⟨W, hw, 0, hw.1, pack.1.symm⟩
  refine ⟨family, h0, family_induct ?_⟩
  intro U hu x hx
  have bound := (hu.2 x hx).1
  exact ⟨family_moved hx (rotate_game hu) (spin_pack x bound),
    family_moved hx (reflect_game hu) (flip_pack x bound),
    family_quiet pack hu x hx, family_forced pack hu x hx⟩

end ProtectiveWithdrawal.Cards
