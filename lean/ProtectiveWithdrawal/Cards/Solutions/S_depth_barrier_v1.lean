module

public import ProtectiveWithdrawal.Cards.Theorems.T_depth_barrier
public import ProtectiveWithdrawal.Cards.Theorems.T_rank_depth
public import ProtectiveWithdrawal.Cards.Theorems.T_replies
public import ProtectiveWithdrawal.Cards.Theorems.T_ranks_first
public import ProtectiveWithdrawal.Cards.Theorems.T_ranks_last
public import Mathlib.Order.MinMax

@[expose] public section

namespace ProtectiveWithdrawal.Cards

set_option maxHeartbeats 16000

private def Stable (V : ℕ → Prop) : Prop :=
  ∀ x, V x → V (PWSpin x) ∧ V (PWFlip x) ∧ PWLive 5 x = true

variable {V W : ℕ → Prop}

private lemma arenaMin {x y : ℕ} (hx : V x) (hy : V y) : V (min x y) := by
  rcases min_choice x y with h | h
  · rw [h]
    exact hx
  · rw [h]
    exact hy

private lemma arenaOrbit (hv : Stable V) {x : ℕ} (hx : V x) : V (PWOrbit x) := by
  have rot (y : ℕ) (hy : V y) : V (min y (min (PWSpin y) (PWSpin (PWSpin y)))) := by
    have hs := (hv y hy).1
    exact arenaMin hy (arenaMin hs (hv _ hs).1)
  let s (y : ℕ) := min y (min (PWSpin y) (PWSpin (PWSpin y)))
  exact @arenaMin V (s x) (s (PWFlip x)) (rot x hx) (rot (PWFlip x) (hv x hx).2.1)

private lemma arenaTurn (hv : Stable V) {x : ℕ} (hx : V x) (a : ℕ) :
    V (PWTurn x a) := by
  have hs := (hv x hx).1
  unfold PWTurn
  split
  · exact hx
  · split
    · exact hs
    · exact (hv _ hs).1

private lemma quietReply (bs : List ℕ) (step : ℕ → ℕ) (within f : ℕ → Bool)
    (hquiet : ∃ b ∈ bs, within (step b) = true ∧ V (step b))
    (h : (bs.all fun b => !within (step b) || f (step b)) = true) :
    ∃ y, V y ∧ f y = true := by
  rw [List.all_eq_true] at h
  refine hquiet.elim fun b hb => ⟨step b, hb.2.2, ?_⟩
  have h' : (!within (step b) || f (step b)) = true := h b hb.1
  rw [hb.2.1] at h'
  exact h'

private lemma forcedReply (ws : List (List ℕ)) (play : List ℕ → Option ℕ) (f : ℕ → Bool)
    (hf : ∃ w ∈ ws, ∃ y, play w = some y ∧ V y)
    (h : (ws.all fun w => match play w with
      | none => true
      | some y => f y) = true) :
    ∃ y, V y ∧ f y = true := by
  rw [List.all_eq_true] at h
  refine hf.elim fun w hw => hw.2.elim fun y hy => ⟨y, hy.2, ?_⟩
  have h' := h w hw.1
  rw [hy.1] at h'
  exact h'

private lemma selectReply {P : Prop} (e a : ℕ) {live quiet forced : Bool} (he : e ≠ 0)
    (hl : live = true) (hq : quiet = true → P) (hf : forced = true → P)
    (h : (if e == 0 then true else if a == 0 then !live
          else if a == 1 then quiet else forced) = true) : P := by
  simp only [beq_iff_eq, ite_eq_right he] at h
  split at h
  · rw [hl] at h
    contradiction
  · split at h
    · exact hq h
    · exact hf h

private lemma earlierData (e z r : ℕ)
    (h : (e != 0 && (e &&& (2^75 - 1)) == z && decide ((e >>> 78) < r)) = true) :
    e ≠ 0 ∧ (e &&& (2^75 - 1)) = z ∧ (e >>> 78) < r := by
  simpa only [Bool.and_eq_true, and_assoc, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] using h

attribute [local irreducible] PWOrbit PWFlip PWTails PWPlay PWBumps PWLive PWPackedStep
  PWPackedWithin PWTurn

attribute [local irreducible] PWBook PWReplies

private lemma rootEarlier (h : T_rank_depth) (w : List ℕ) (hw : w ∈ PWReplies)
    (y : ℕ) (hp : PWPlay 0 (PWBump 4 :: w) = some y) :
    PWEarlier PWBook 13 y = true := by
  have ht := List.all_eq_true.mp h.1 w hw
  rw [hp] at ht
  exact ht

private lemma rowZero (live : ℕ → ℕ → Bool) (bumps : List ℕ) (step : ℕ → ℕ → ℕ)
    (within : ℕ → ℕ → Bool) (earlier : PWTable → ℕ → ℕ → Bool)
    (turn : ℕ → ℕ → ℕ) (play : ℕ → List ℕ → Option ℕ) (first : ℕ)
    (t : PWTable) (ws : List (List ℕ)) (i : ℕ)
    (h : PWRowTest live bumps step within earlier turn play first t ws i = true)
    (he : t.1 i ≠ 0) (ha : ((t.1 i >>> 75) &&& 7) = 0)
    (hl : live 5 (t.1 i &&& (2^75 - 1)) = true) : False := by
  simp only [PWRowTest, beq_iff_eq, ite_eq_right he, ha, ite_true, hl] at h
  contradiction

private lemma rowReply (live : ℕ → ℕ → Bool) (bumps : List ℕ) (step : ℕ → ℕ → ℕ)
    (within : ℕ → ℕ → Bool) (earlier : PWTable → ℕ → ℕ → Bool)
    (turn : ℕ → ℕ → ℕ) (play : ℕ → List ℕ → Option ℕ) (first : ℕ)
    (t : PWTable) (ws : List (List ℕ)) (i : ℕ)
    (hl : ∀ x, V x → live 5 x = true)
    (hq : ∀ x, V x → ∃ b ∈ bumps, within (step x b) 4 = true ∧ W (step x b))
    (ht : ∀ x, V x → ∀ a, V (turn x a))
    (hf : ∀ x, V x → ∃ w ∈ ws, ∃ y, play x (first :: w) = some y ∧ W y)
    (h : PWRowTest live bumps step within earlier turn play first t ws i = true)
    (he : t.1 i ≠ 0) (hx : V (t.1 i &&& (2^75 - 1))) :
    ∃ y, W y ∧ earlier t (t.1 i >>> 78) y = true := by
  let x := t.1 i &&& (2^75 - 1)
  let a := (t.1 i >>> 75) &&& 7
  let f := earlier t (t.1 i >>> 78)
  let replay := fun w => play (turn x a) (first :: w)
  exact @selectReply (∃ y, W y ∧ f y = true) (t.1 i) a (live 5 x)
    (bumps.all fun b => !within (step x b) 4 || f (step x b))
    (ws.all fun w => match replay w with
      | none => true
      | some y => f y)
    he (hl x hx)
    (quietReply bumps (step x) (fun y => within y 4) f (hq x hx))
    (forcedReply ws replay f (hf (turn x a) (ht x hx a))) h

private def Moves (V W : ℕ → Prop) (ws : List (List ℕ)) : Prop :=
  ∀ x, V x →
    (∃ b ∈ PWBumps, PWPackedWithin (PWPackedStep x b) 4 = true ∧
      W (PWPackedStep x b)) ∧
    ∃ w ∈ ws, ∃ y, PWPlay x (PWBump 4 :: w) = some y ∧ W y

private lemma locate (t : PWTable) (hv : Stable V) (x r : ℕ) (hx : V x)
    (he : PWEarlier t r x = true) :
    ∃ i, i < 16381 ∧ t.1 i ≠ 0 ∧ V (t.1 i &&& (2^75 - 1)) ∧ (t.1 i >>> 78) < r := by
  let i := PWIndex t (PWOrbit x)
  have data := earlierData (t.1 i) (PWOrbit x) r he
  have hi : i < 16381 := Nat.mod_lt _ (by decide)
  have hkey : V (t.1 i &&& (2^75 - 1)) :=
    Eq.mpr (congrArg V data.2.1) (arenaOrbit hv hx)
  exact ⟨i, hi, data.1, hkey, data.2.2⟩

private lemma advance (t : PWTable) (ws : List (List ℕ))
    (hv : Stable V) (hm : Moves V W ws)
    (i : ℕ) (h : PWRow t ws i = true) (he : t.1 i ≠ 0)
    (hx : V (t.1 i &&& (2^75 - 1))) :
    ∃ y, W y ∧ PWEarlier t (t.1 i >>> 78) y = true := by
  exact @rowReply V W PWLive PWBumps PWPackedStep PWPackedWithin PWEarlier
    PWTurn PWPlay (PWBump 4) t ws i (fun x hx => (hv x hx).2.2)
    (fun x hx => (hm x hx).1) (fun _ hx => arenaTurn hv hx)
    (fun x hx => (hm x hx).2) h he hx

-- A rank below s + 2 at stage s leaves at most rank one at stage zero.
private lemma exclude (t : PWTable) (ws : List (List ℕ)) (A : ℕ → ℕ → Prop)
    (stable : ∀ j, Stable (A j)) (moves : ∀ j, Moves (A (j+1)) (A j) ws)
    (rows : ∀ i, i < 16381 → PWRow t ws i = true)
    (low : ∀ i, i < 16381 → (t.1 i >>> 78) ≤ 1 → ((t.1 i >>> 75) &&& 7) = 0) :
    ∀ s r x, r ≤ s + 2 → A s x → PWEarlier t r x = true → False := by
  intro s
  induction s with
  | zero =>
    intro r x hr hx he
    obtain ⟨i, hi, hn, hk, hu⟩ := locate t (stable 0) x r hx he
    have ha := low i hi (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hu hr))
    exact rowZero PWLive PWBumps PWPackedStep PWPackedWithin PWEarlier
      PWTurn PWPlay (PWBump 4) t ws i (rows i hi) hn ha (stable 0 _ hk).2.2
  | succ s ih =>
    intro r x hr hx he
    obtain ⟨i, hi, hn, hk, hu⟩ := locate t (stable (s+1)) x r hx he
    have hs : (t.1 i >>> 78) ≤ s + 2 := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hu hr)
    exact (advance t ws (stable (s+1)) (moves s) i (rows i hi) hn hk).elim fun y hy =>
      ih _ y hs hy.1 hy.2

/-- At zero use the forced reply directly. Its rank is below thirteen
at stage eleven. Every subsequent row reduces the stage and the rank. -/
theorem S_depth_barrier_v1 (depth : T_rank_depth) (replies : T_replies)
    (left : T_ranks_first) (right : T_ranks_last) : T_depth_barrier := by
  intro A stable step hzero
  have moves (j : ℕ) : Moves (A (j+1)) (A j) PWReplies :=
    Eq.mpr (congrArg (Moves (A (j+1)) (A j)) replies.1) (step j)
  have rows (i : ℕ) (hi : i < 16381) : PWRow PWBook PWReplies i = true := by
    rcases lt_or_ge i 8192 with hlt | hge
    · exact left.2 i hlt
    · exact right i hge (hi.trans (by decide))
  refine (moves 11 0 hzero).2.elim fun w hw => hw.2.elim fun y hy => ?_
  exact exclude PWBook PWReplies A stable moves rows depth.2 11 13 y
    (Nat.le_refl _) hy.2 (rootEarlier depth w hw.1 y hy.1)

end ProtectiveWithdrawal.Cards
