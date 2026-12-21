module

public import ProtectiveWithdrawal.Cards.Theorems.T_barrier
public import Mathlib.Order.MinMax

@[expose] public section

namespace ProtectiveWithdrawal.Cards

set_option maxHeartbeats 16000

variable {V : ℕ → Prop}

private lemma arenaMin {x y : ℕ} (hx : V x) (hy : V y) : V (min x y) := by
  rcases min_choice x y with h | h
  · rw [h]
    exact hx
  · rw [h]
    exact hy

private lemma arenaOrbit (hv : PWArena V) {x : ℕ} (hx : V x) : V (PWOrbit x) := by
  have rot (y : ℕ) (hy : V y) : V (min y (min (PWSpin y) (PWSpin (PWSpin y)))) := by
    have hs := (hv.2 y hy).1
    exact arenaMin hy (arenaMin hs (hv.2 _ hs).1)
  let s (y : ℕ) := min y (min (PWSpin y) (PWSpin (PWSpin y)))
  exact @arenaMin V (s x) (s (PWFlip x)) (rot x hx) (rot (PWFlip x) (hv.2 x hx).2.1)

private lemma arenaTurn (hv : PWArena V) {x : ℕ} (hx : V x) (a : ℕ) :
    V (PWTurn x a) := by
  have hs := (hv.2 x hx).1
  unfold PWTurn
  split
  · exact hx
  · split
    · exact hs
    · exact (hv.2 _ hs).1

private lemma arenaLive (hv : PWArena V) (n x : ℕ) (hx : V x) : PWLive n x = true := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, hb, hw, hy⟩ := (hv.2 x hx).2.2.1
    rw [PWLive, List.any_eq_true]
    refine ⟨b, hb, ?_⟩
    dsimp only
    rw [Bool.and_eq_true]
    exact ⟨hw, ih _ hy⟩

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

private def Replies (V : ℕ → Prop) (ws : List (List ℕ)) : Prop :=
  ∀ x, V x → ∃ w ∈ ws, ∃ y, PWPlay x (PWBump 4 :: w) = some y ∧ V y

private lemma arenaExclusion (hv : PWArena V) {t : PWTable}
    (reply : ∀ i, i < 16381 → t.1 i ≠ 0 → V (t.1 i &&& (2^75 - 1)) →
      ∃ y, V y ∧ PWEarlier t (t.1 i >>> 78) y = true) :
    ∀ r x, V x → PWEarlier t r x = true → False := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro x hx he
    let i := PWIndex t (PWOrbit x)
    have data := earlierData (t.1 i) (PWOrbit x) r he
    have hi : i < 16381 := Nat.mod_lt _ (by decide)
    have hkey : V (t.1 i &&& (2^75 - 1)) :=
      Eq.mpr (congrArg V data.2.1) (arenaOrbit hv hx)
    exact (reply i hi data.1 hkey).elim fun y hy =>
      ih _ data.2.2 y hy.1 hy.2

private lemma finishBarrier
    (reply : ∀ {V : ℕ → Prop}, PWArena V → ∀ {t : PWTable} {ws : List (List ℕ)},
      Replies V ws → ∀ i, PWRow t ws i = true → t.1 i ≠ 0 →
      V (t.1 i &&& (2^75 - 1)) → ∃ y, V y ∧ PWEarlier t (t.1 i >>> 78) y = true) :
    T_barrier := by
  intro t ws hws hzero hall hV
  refine hV.elim fun V hv => ?_
  have hf : Replies V ws :=
    Eq.mpr (congrArg (Replies V) hws) (fun x hx => (hv.2 x hx).2.2.2)
  exact arenaExclusion hv (t := t) (fun i hi => reply hv hf i (hall i hi)) 19 0 hv.1 hzero

private lemma rowReply (live : ℕ → ℕ → Bool) (bumps : List ℕ) (step : ℕ → ℕ → ℕ)
    (within : ℕ → ℕ → Bool) (earlier : PWTable → ℕ → ℕ → Bool)
    (turn : ℕ → ℕ → ℕ) (play : ℕ → List ℕ → Option ℕ) (first : ℕ)
    (t : PWTable) (ws : List (List ℕ)) (i : ℕ)
    (hl : ∀ x, V x → live 5 x = true)
    (hq : ∀ x, V x → ∃ b ∈ bumps, within (step x b) 4 = true ∧ V (step x b))
    (ht : ∀ x, V x → ∀ a, V (turn x a))
    (hf : ∀ x, V x → ∃ w ∈ ws, ∃ y, play x (first :: w) = some y ∧ V y)
    (h : PWRowTest live bumps step within earlier turn play first t ws i = true)
    (he : t.1 i ≠ 0) (hx : V (t.1 i &&& (2^75 - 1))) :
    ∃ y, V y ∧ earlier t (t.1 i >>> 78) y = true := by
  let x := t.1 i &&& (2^75 - 1)
  let a := (t.1 i >>> 75) &&& 7
  let f := earlier t (t.1 i >>> 78)
  let replay := fun w => play (turn x a) (first :: w)
  exact @selectReply (∃ y, V y ∧ f y = true) (t.1 i) a (live 5 x)
    (bumps.all fun b => !within (step x b) 4 || f (step x b))
    (ws.all fun w => match replay w with
      | none => true
      | some y => f y)
    he (hl x hx)
    (quietReply bumps (step x) (fun y => within y 4) f (hq x hx))
    (forcedReply ws replay f (hf (turn x a) (ht x hx a))) h

/-- The exact key check transfers arena membership to the selected slot.
Every admissible response supplied by the arena then lowers the rank. -/
theorem S_barrier_v1 : T_barrier := by
  apply finishBarrier
  intro V hv t ws hf i h he hx
  exact @rowReply V PWLive PWBumps PWPackedStep PWPackedWithin PWEarlier
    PWTurn PWPlay (PWBump 4) t ws i (arenaLive hv 5)
    (fun x hx => (hv.2 x hx).2.2.1) (fun _ hx => arenaTurn hv hx) hf h he hx

end ProtectiveWithdrawal.Cards
