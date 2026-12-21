module

public import ProtectiveWithdrawal.Cards.Theorems.T_eligibility
public import ProtectiveWithdrawal.Cards.Theorems.T_policy_count
public import ProtectiveWithdrawal.Cards.Theorems.T_greedy_count
public import ProtectiveWithdrawal.Cards.Theorems.T_spread_load
public import ProtectiveWithdrawal.Cards.Theorems.T_quiet_tail
public import ProtectiveWithdrawal.Cards.Theorems.T_quiet_window
public import ProtectiveWithdrawal.Cards.Theorems.T_window_lift
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Cast.Order.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- A real capacity below the least feasible integer would also make
-- its predecessor feasible. The silent input rules out a negative bound.
private lemma leastCapacity {k g U : ℕ} {R : Finset (PWReader k)}
    {A : PWReader k → Finset (PWReader k)} (upper : PWFeasible g R A U) :
    ∃ B : ℝ, PWMinimum g R A B ∧ B ≤ (U : ℝ) := by
  classical
  have hex : ∃ n : ℕ, PWFeasible g R A n := ⟨U, upper⟩
  refine ⟨↑(Nat.find hex), ⟨Nat.find_spec hex, ?_⟩, Nat.cast_le.mpr (Nat.find_min' hex upper)⟩
  rintro B ⟨policy, causal, works⟩
  apply le_of_not_gt
  intro hB
  have below (x : ℕ) (hx : (x : ℝ) ≤ B) : x < Nat.find hex :=
    Nat.cast_lt.mp (lt_of_le_of_lt hx hB)
  have quiet : PWLegal g R (fun _ => none) :=
    ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (h rfl).elim⟩
  obtain ⟨X, _, _, bound⟩ := (works _ quiet).2
  have pos : 0 < Nat.find hex :=
    lt_of_le_of_lt (Nat.zero_le _) (below _ (bound 0 ⟨0, Nat.succ_pos _⟩))
  apply Nat.find_min hex (Nat.sub_lt pos Nat.zero_lt_one)
  refine ⟨policy, causal, ?_⟩
  intro a ha
  obtain ⟨honors, Y, initial, step, bounded⟩ := works a ha
  exact ⟨honors, Y, initial, step,
    fun t i => Nat.cast_le.mpr (Nat.le_sub_one_of_lt (below _ (bounded t i)))⟩

/-- Combine the count tests and the integral load bound for arbitrary
requesters. For all readers, the quiet tail forces the sharp lower bound
and the window test, whose converse uses the lifted rotation. -/
theorem S_eligibility_v1 (necessary : T_policy_count) (greedy : T_greedy_count)
    (spread : T_spread_load) (tail : T_quiet_tail) (window : T_quiet_window)
    (lift : T_window_lift) : T_eligibility := by
  unfold T_eligibility
  intro k g A hk hg ha
  constructor
  · intro R
    have count : (∃ B : ℝ, PWFeasible g R A B) → ∀ i ∈ R, 2 * k + 1 ≤ g * (A i).card := by
      rintro ⟨B, policy, causal, works⟩
      exact necessary k g R A hk hg policy B causal works
    have upper (hc : ∀ i ∈ R, 2 * k + 1 ≤ g * (A i).card) :
        PWFeasible g R A ↑(4 * k * (k + 1) : ℕ) := by
      obtain ⟨policy, causal, works⟩ := greedy k g R A hk hg hc
      refine ⟨policy, causal, ?_⟩
      intro a legal
      obtain ⟨honors, N, zero, step, balanced⟩ := works a legal
      obtain ⟨X, initial, update, bound⟩ := spread k hk (policy a) N zero step balanced
      exact ⟨honors, X, initial, update, fun t i => Nat.cast_le.mpr (bound t i)⟩
    exact ⟨⟨count, fun hc => ⟨_, upper hc⟩⟩, fun h => leastCapacity (upper (count h))⟩
  · let L : ℝ := ↑(4 * k + 1 : ℕ)
    have sharp (B : ℝ) (feasible : PWFeasible g Finset.univ A B) (hb : B ≤ L) :
        B = L ∧ PWWindow g A :=
      window k g A B hk hg hb (tail k g A B hk hg ha feasible)
    have lower (B : ℝ) (feasible : PWFeasible g Finset.univ A B) : L ≤ B := by
      rcases le_total L B with h | h
      · exact h
      · exact (sharp B feasible h).1.ge
    refine ⟨fun B h => lower B h.1, fun h => (sharp L h.1 le_rfl).2, ?_⟩
    intro hw
    obtain ⟨policy, causal, works⟩ := lift k g A hk hg ha hw
    refine ⟨⟨policy, causal, ?_⟩, lower⟩
    intro a legal
    exact ⟨(works a legal).1, (works a legal).2.1⟩

end ProtectiveWithdrawal.Cards
