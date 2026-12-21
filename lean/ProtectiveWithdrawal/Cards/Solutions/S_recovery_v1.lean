module

public import ProtectiveWithdrawal.Cards.Theorems.T_recovery
public import ProtectiveWithdrawal.Cards.Theorems.T_threshold
public import ProtectiveWithdrawal.Cards.Theorems.T_upper_lift
public import ProtectiveWithdrawal.Cards.Theorems.T_lower_bridge
public import ProtectiveWithdrawal.Cards.Theorems.T_arena
public import ProtectiveWithdrawal.Cards.Theorems.T_replies
public import ProtectiveWithdrawal.Cards.Theorems.T_barrier
public import ProtectiveWithdrawal.Cards.Theorems.T_ranks_first
public import ProtectiveWithdrawal.Cards.Theorems.T_ranks_last
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Monotone

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- At a fixed date the load only observes finitely many policy outputs.
private noncomputable def load (R : ℝ) (p : PWPolicy 7) (a : PWStream 7) :
    ℕ → PWReader 7 → ℝ
  | 0, _ => 0
  | t + 1, i =>
    if PWDist (p a t) i % 2 = 1 then max 0 (load R p a t i - R) else load R p a t i + 7

private lemma evaluation (a : PWStream 7) (t : ℕ) :
    Continuous (fun z : ℝ × PWPolicy 7 => z.2 a t) := by
  have h : Continuous (fun p : PWPolicy 7 => p a t) := continuous_apply_apply a t
  exact h.comp continuous_snd

private lemma loadLocal (R : ℝ) (a : PWStream 7) (t : ℕ) (i : PWReader 7) :
    IsLocallyConstant (fun z : ℝ × PWPolicy 7 => load R z.2 a t i) := by
  induction t with
  | zero => exact IsLocallyConstant.of_constant _ (fun _ _ => rfl)
  | succ t ih =>
    have he := (IsLocallyConstant.iff_continuous _).mpr (evaluation a t)
    exact he.comp₂ ih (fun e x => if PWDist e i % 2 = 1 then max 0 (x - R) else x + 7)

private def pairs (R : ℝ) : Set (ℝ × PWPolicy 7) :=
  {z | PWCausal z.2 ∧ ∀ a, PWLegal 5 Finset.univ a →
      (∀ t i, a t = some i → z.2 a t ∈ PWAuth (PWOutside 7 2) i) ∧
      (∀ t i, load R z.2 a t i ≤ z.1)}

private lemma closedPairs (R : ℝ) : IsClosed (pairs R) := by
  simp only [pairs, PWCausal, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_eq (evaluation a t) (evaluation b t)
  · refine isClosed_iInter fun a => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun t => isClosed_iInter fun i => isClosed_iInter fun _ => ?_
      exact (isClosed_discrete {e | e ∈ PWAuth (PWOutside 7 2) i}).preimage (evaluation a t)
    · exact isClosed_iInter fun t => isClosed_iInter fun i =>
        isClosed_le (loadLocal R a t i).continuous continuous_fst

-- Remove the load witnesses by uniqueness along each legal stream.
private lemma projection (R : ℝ) :
    {B | PWRecFeasible R B} = Prod.fst '' pairs R := by
  ext B
  constructor
  · rintro ⟨p, hp, hs⟩
    refine ⟨(B, p), ⟨hp, ?_⟩, rfl⟩
    intro a ha
    obtain ⟨hreq, X, h0, hstep, hb⟩ := hs a ha
    refine ⟨hreq, ?_⟩
    intro t i
    have h : load R p a t i = X t i := by
      induction t with
      | zero => exact (h0 i).symm
      | succ t ih => rw [load, hstep, ih]
    exact h.le.trans (hb t i)
  · rintro ⟨⟨C, p⟩, ⟨hp, hs⟩, rfl⟩
    refine ⟨p, hp, ?_⟩
    intro a ha
    exact ⟨(hs a ha).1, load R p a, fun _ => rfl, fun _ _ => rfl, (hs a ha).2⟩

private lemma leastCapacity {R B : ℝ} (h : PWRecFeasible R B) :
    ∃ C, IsLeast {D | PWRecFeasible R D} C ∧ C ≤ B := by
  have hc : IsClosed {D | PWRecFeasible R D} := by
    rw [projection]
    exact isClosedMap_fst_of_compactSpace _ (closedPairs R)
  have hl : BddBelow {D | PWRecFeasible R D} := by
    refine ⟨0, ?_⟩
    rintro D ⟨p, _, hs⟩
    have hq : PWLegal 5 Finset.univ (fun _ : ℕ => (none : Option (PWReader 7))) :=
      ⟨fun _ _ _ => Finset.mem_univ _, fun _ _ _ hn => (hn rfl).elim⟩
    obtain ⟨_, X, h0, _, hb⟩ := hs _ hq
    exact (h0 0).symm.le.trans (hb 0 0)
  have hm := hc.isLeast_csInf ⟨B, h⟩ hl
  exact ⟨_, hm, hm.2 h⟩

-- Reuse the two verified ranges of slots without evaluating the table.
private lemma noGame (arena : T_arena) (replies : T_replies) (barrier : T_barrier)
    (left : T_ranks_first) (right : T_ranks_last) : ¬ ∃ W, PWRecGame W := by
  intro h
  refine barrier PWBook PWReplies replies.1 left.1 ?_ (arena h)
  intro i hi
  rcases lt_or_ge i 8192 with hlt | hge
  · exact left.2 i hlt
  · exact right i hge (hi.trans (by decide))

/-- Combine the counting bound and the invariant policy with attainment
by compactness. At equality the rank certificate excludes all smaller
capacities through the reduction to the scaled game. -/
theorem S_recovery_v1 (threshold : T_threshold) (upper : T_upper_lift)
    (bridge : T_lower_bridge) (arena : T_arena) (replies : T_replies)
    (barrier : T_barrier) (left : T_ranks_first) (right : T_ranks_last) :
    T_recovery := by
  constructor
  · intro R hR
    refine ⟨⟨?_, fun hr => ⟨_, upper R hr⟩⟩, fun hr => leastCapacity (upper R hr)⟩
    rintro ⟨B, hb⟩
    exact threshold R B hR hb
  · refine ⟨upper _ le_rfl, ?_⟩
    intro B hb
    exact le_of_not_gt fun hlt =>
      noGame arena replies barrier left right (bridge B hlt hb)

end ProtectiveWithdrawal.Cards
