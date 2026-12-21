module

public import ProtectiveWithdrawal.Cards.Theorems.T_negative_sound
public import ProtectiveWithdrawal.Cards.Theorems.T_level_order
public import ProtectiveWithdrawal.Cards.Theorems.T_replies
public import ProtectiveWithdrawal.Cards.Theorems.T_rank_depth
public import ProtectiveWithdrawal.Cards.Theorems.T_ranks_first
public import ProtectiveWithdrawal.Cards.Theorems.T_ranks_last

@[expose] public section

namespace ProtectiveWithdrawal.Cards

set_option Elab.async false
set_option maxHeartbeats 16000

attribute [local irreducible] PWOrbit PWFlip PWSpin PWTails PWPlay PWBumps PWLive
  PWPackedStep PWPackedWithin PWPackedGE PWBook PWReplies

private lemma alive {j x : ℕ} (h : PWLevel j x) : PWLive 5 x = true := by
  cases j <;> rw [PWLevel] at h
  · exact h
  · exact h.1

private lemma moves {ws : List (List ℕ)} (hw : ws = PWTails) (a : ℕ)
    {j x : ℕ} (h : PWLevel (j+1) x) :
    (∃ b ∈ PWBumps, PWPackedWithin (PWPackedStep x b) 4 = true ∧
      PWLevel j (PWOrbit (PWPackedStep x b))) ∧
    ∃ w ∈ ws, ∃ y, PWPlay (PWTurn x a) (PWBump 4 :: w) = some y ∧
      PWLevel j (PWOrbit y) := by
  rw [PWLevel] at h
  rw [hw]
  refine ⟨h.2.1, h.2.2 _ ?_⟩
  unfold PWTurn
  split
  · simp
  · split <;> simp

attribute [local irreducible] PWLevel PWTurn PWNegLink


variable {V : ℕ → Prop}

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

private lemma rowZero (live : ℕ → ℕ → Bool) (bumps : List ℕ) (step : ℕ → ℕ → ℕ)
    (within : ℕ → ℕ → Bool) (earlier : PWTable → ℕ → ℕ → Bool)
    (turn : ℕ → ℕ → ℕ) (play : ℕ → List ℕ → Option ℕ) (first : ℕ)
    (t : PWTable) (ws : List (List ℕ)) (i : ℕ)
    (h : PWRowTest live bumps step within earlier turn play first t ws i = true)
    (he : t.1 i ≠ 0) (ha : ((t.1 i >>> 75) &&& 7) = 0)
    (hl : live 5 (t.1 i &&& (2^75 - 1)) = true) : False := by
  simp only [PWRowTest, beq_iff_eq, ite_eq_right he, ha, ite_true, hl] at h
  contradiction

private lemma bookChoice (live : ℕ → ℕ → Bool) (bumps : List ℕ) (step : ℕ → ℕ → ℕ)
    (within : ℕ → ℕ → Bool) (earlier : PWTable → ℕ → ℕ → Bool)
    (turn : ℕ → ℕ → ℕ) (play : ℕ → List ℕ → Option ℕ) (first : ℕ)
    (t : PWTable) (ws : List (List ℕ)) (i : ℕ)
    (h : PWRowTest live bumps step within earlier turn play first t ws i = true)
    (he : t.1 i ≠ 0) (hl : live 5 (t.1 i &&& (2^75-1)) = true)
    (hm : let x := t.1 i &&& (2^75-1)
          let a := (t.1 i >>> 75) &&& 7
          (∃ b ∈ bumps, within (step x b) 4 = true ∧ V (step x b)) ∧
          ∃ w ∈ ws, ∃ y, play (turn x a) (first :: w) = some y ∧ V y) :
    ∃ y, V y ∧ earlier t (t.1 i >>> 78) y = true := by
  let x := t.1 i &&& (2^75-1)
  let a := (t.1 i >>> 75) &&& 7
  let f := earlier t (t.1 i >>> 78)
  let replay := fun w => play (turn x a) (first :: w)
  exact @selectReply (∃ y, V y ∧ f y = true) (t.1 i) a (live 5 x)
    (bumps.all fun b => !within (step x b) 4 || f (step x b))
    (ws.all fun w => match replay w with
      | none => true
      | some y => f y)
    he hl (quietReply bumps (step x) (fun y => within y 4) f hm.1)
    (forcedReply ws replay f hm.2) h

private def BookLoss (t : PWTable) (j : ℕ) : Prop :=
  ∀ i, i < 16381 → t.1 i ≠ 0 → (t.1 i >>> 78) ≤ j+1 →
    ¬ PWLevel j (t.1 i &&& (2^75-1))

private lemma bookLoss (t : PWTable) {ws : List (List ℕ)} (hw : ws = PWTails)
    (rows : ∀ i, i < 16381 → PWRow t ws i = true)
    (low : ∀ i, i < 16381 → (t.1 i >>> 78) ≤ 1 → ((t.1 i >>> 75) &&& 7) = 0) :
    ∀ j, BookLoss t j := by
  intro j
  induction j with
  | zero =>
    intro i hi he hr h
    exact rowZero PWLive PWBumps PWPackedStep PWPackedWithin PWEarlier
      PWTurn PWPlay (PWBump 4) t ws i (rows i hi) he (low i hi hr) (alive h)
  | succ j ih =>
    intro i hi he hr h
    have hm := moves hw ((t.1 i >>> 75) &&& 7) h
    obtain ⟨y, hy, hl⟩ := @bookChoice (fun z => PWLevel j (PWOrbit z))
      PWLive PWBumps PWPackedStep PWPackedWithin PWEarlier PWTurn PWPlay (PWBump 4)
      t ws i (rows i hi) he (alive h) hm
    let k := PWIndex t (PWOrbit y)
    have hk : k < 16381 := Nat.mod_lt _ (by decide)
    have data := earlierData (t.1 k) (PWOrbit y) (t.1 i >>> 78) hl
    exact ih k hk data.1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le data.2.2 hr))
      (Eq.mpr (congrArg (PWLevel j) data.2.1) hy)

-- A link can also be used at a later stage. Pass the larger stage
-- to the row exclusions themselves, keeping the same comparison.
private def AuxLoss (t : PWNegTable) (j : ℕ) : Prop :=
  ∀ i, i < 2107 → (t.1 i >>> 78) ≤ j → ¬ PWLevel j (t.1 i &&& (2^75-1))

private lemma compareState (ord : T_level_order) {j y b g : ℕ}
    (h : PWNegCompare y b g = true) (hy : PWLevel j (PWOrbit y)) : PWLevel j b := by
  simp only [PWNegCompare, Bool.and_eq_true, beq_iff_eq] at h
  refine ord.2 j y b _ h.1.1.2 h.1.2 ?_ h.2 hy
  split_ifs <;> simp

private lemma useLink (ord : T_level_order) {t : PWNegTable} {j d y c : ℕ}
    (hb : BookLoss PWBook j) (ha : AuxLoss t j) (hd : d ≤ j)
    (h : PWNegLink t d y c = true) (hy : PWLevel j (PWOrbit y)) : False := by
  simp only [PWNegLink] at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    exact hb _ h.1.1.1 h.1.1.2 (Nat.le_trans h.1.2 (Nat.succ_le_succ hd))
      (compareState ord h.2 hy)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ha _ h.1.1 (Nat.le_trans h.1.2 hd) (compareState ord h.2 hy)

private lemma indexed {α : Type} {x : α} {xs : List α} (hx : x ∈ xs) :
    ∃ k, (x, k) ∈ xs.zipIdx := by
  have hm : x ∈ xs.zipIdx.map Prod.fst := by
    rw [List.zipIdx_map_fst]
    exact hx
  obtain ⟨⟨a, k⟩, h, e⟩ := List.mem_map.mp hm
  change a = x at e
  exact ⟨k, e ▸ h⟩

private lemma nonzeroDepth (a d : ℕ) (live : Bool) (bumps : List ℕ) (ws : List (List ℕ))
    (step : ℕ → ℕ) (within : ℕ → Bool) (play : List ℕ → Option ℕ)
    (link : ℕ → ℕ → Bool) (hl : live = true)
    (r : PWNegRowTest a d live bumps ws step within play link = true) : 0 < d := by
  unfold PWNegRowTest at r
  split at r
  · rw [hl] at r
    contradiction
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp r).1).1

private lemma auxChoice (a d : ℕ) (live : Bool) (bumps : List ℕ) (ws : List (List ℕ))
    (step : ℕ → ℕ) (within : ℕ → Bool) (play : List ℕ → Option ℕ)
    (link : ℕ → ℕ → Bool) (hl : live = true)
    (hm : (∃ b ∈ bumps, within (step b) = true ∧ V (step b)) ∧
      ∃ w ∈ ws, ∃ y, play w = some y ∧ V y)
    (r : PWNegRowTest a d live bumps ws step within play link = true) :
    ∃ y k, V y ∧ link y k = true := by
  unfold PWNegRowTest at r
  split at r
  · rw [hl] at r
    contradiction
  · have checks := (Bool.and_eq_true_iff.mp r).2
    split at checks
    · obtain ⟨b, hb, hy, hv⟩ := hm.1
      obtain ⟨k, hk⟩ := indexed hb
      have hs : (!within (step b) || link (step b) k) = true :=
        List.all_eq_true.mp checks (b,k) hk
      rw [hy] at hs
      exact ⟨step b, k, hv, hs⟩
    · obtain ⟨w, hw', y, hy, hv⟩ := hm.2
      obtain ⟨k, hk⟩ := indexed hw'
      have hs := List.all_eq_true.mp checks (w,k) hk
      dsimp only at hs
      rw [hy] at hs
      exact ⟨y, k, hv, hs⟩

private lemma auxLoss (ord : T_level_order) (hb : ∀ j, BookLoss PWBook j)
    (t : PWNegTable) {ws : List (List ℕ)} (hw : ws = PWTails)
    (rows : ∀ i, i < 2107 → PWNegRow t ws i = true) :
    ∀ j, AuxLoss t j := by
  intro j
  induction j with
  | zero =>
    intro i hi hd h
    let x := t.1 i &&& (2^75-1)
    let a := (t.1 i >>> 75) &&& 7
    let d := t.1 i >>> 78
    exact Nat.not_lt_of_ge hd (nonzeroDepth a d (PWLive 5 x) PWBumps ws
      (PWPackedStep x) (fun y => PWPackedWithin y 4)
      (fun w => PWPlay (PWTurn x a) (PWBump 4 :: w))
      (fun y k => PWNegLink t (d-1) y (PWReadPart 18 (t.2.1 i) k)) (alive h) (rows i hi))
  | succ j ih =>
    intro i hi hd h
    let x := t.1 i &&& (2^75-1)
    let a := (t.1 i >>> 75) &&& 7
    let d := t.1 i >>> 78
    obtain ⟨y, k, hy, hl⟩ := @auxChoice (fun z => PWLevel j (PWOrbit z))
      a d (PWLive 5 x) PWBumps ws (PWPackedStep x) (fun y => PWPackedWithin y 4)
      (fun w => PWPlay (PWTurn x a) (PWBump 4 :: w))
      (fun y k => PWNegLink t (d-1) y (PWReadPart 18 (t.2.1 i) k))
      (alive h) (moves hw a h) (rows i hi)
    exact useLink ord (hb j) ih (Nat.sub_le_sub_right hd 1) hl hy

/-- First exclude all occupied book keys within rank j+1. Then induct
on the stage of an auxiliary exclusion, using the verified comparison
to pass from a legal reply to the key of either table. -/
theorem S_negative_sound_v1 (ord : T_level_order) (replies : T_replies)
    (depth : T_rank_depth) (left : T_ranks_first) (right : T_ranks_last) :
    T_negative_sound := by
  have rows (i : ℕ) (hi : i < 16381) : PWRow PWBook PWReplies i = true := by
    rcases lt_or_ge i 8192 with h | h
    · exact left.2 i h
    · exact right i h (hi.trans (by decide))
  have hb := bookLoss PWBook replies.1 rows depth.2
  intro t ht j y cert hl
  exact useLink ord (hb j) (auxLoss ord hb t replies.1 ht j) (Nat.le_refl j) hl

end ProtectiveWithdrawal.Cards
