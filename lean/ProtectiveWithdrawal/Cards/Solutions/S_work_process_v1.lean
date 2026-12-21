module

public import ProtectiveWithdrawal.Cards.Theorems.T_work_process
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace ProtectiveWithdrawal.Cards

open MeasureTheory
open scoped ENNReal

private lemma integral_supported {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {s : Set Ω} (hs : MeasurableSet s) (f : Ω → ℝ≥0∞) (hz : ∀ ω, ω ∉ s → f ω = 0) :
    (∫⁻ ω, f ω ∂ν) = ∫⁻ ω in s, f ω ∂ν := by
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro ω
  by_cases h : ω ∈ s
  · exact (Set.indicator_of_mem h f).symm
  · exact (hz ω h).trans (Set.indicator_of_notMem h f).symm

private lemma integral_count {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (E : ℕ → Set Ω) (hE : ∀ i, MeasurableSet (E i)) :
    (∫⁻ ω, ∑' i, (E i).indicator (1 : Ω → ℝ≥0∞) ω ∂ν) = ∑' i, ν (E i) := by
  rw [lintegral_tsum (f := fun i => (E i).indicator (1 : Ω → ℝ≥0∞))
    (fun i => (measurable_one.indicator (hE i)).aemeasurable)]
  exact tsum_congr fun i => lintegral_indicator_one (hE i)

private lemma pool_means {a p : ℕ → ℕ → ℝ≥0∞} {v : ℝ≥0∞}
    (rule : (∀ j i, a j i = p j i * v) ∨ (∀ j, (∑' i, a j i) = (∑' i, p j i) * v)) :
    ∀ j, (∑' i, a j i) = (∑' i, p j i) * v := by
  rcases rule with separate | pooled
  · intro j
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr (separate j)
  · exact pooled

/-- For each child the parent fibers partition its event. For each parent
the child count and hours vanish off its event. Integrate both, then
exchange the nonnegative sums with expectation before using the series
calculation. -/
theorem S_work_process_v1 : T_work_process := by
  intro Ω m ν hν q h μ hh hμ hlt live hours parent events start meas zeroOff
    parentMeas parentLive edge cost offspring work expected
  let p (j i : ℕ) := ν (live j i)
  let x (j i : ℕ) := ∫⁻ ω, hours j i ω ∂ν
  let c (j i l : ℕ) := ν (edge j i l)
  have init (i : ℕ) : p 0 i = if i < q then 1 else 0 := by
    unfold p
    rw [start]
    split
    · exact measure_univ
    · exact measure_empty
  have edgeMeas (j i l : ℕ) : MeasurableSet (edge j i l) :=
    (events (j + 1) l).inter (measurableSet_eq.preimage (parentMeas j l))
  have rows (j i : ℕ) : (∑' l, c j i l) =
      ∫⁻ ω in live j i, ∑' l, (edge j i l).indicator (1 : Ω → ℝ≥0∞) ω ∂ν := by
    refine (integral_count ν (edge j i) (edgeMeas j i)).symm.trans ?_
    apply integral_supported ν (events j i)
    intro ω ho
    have absent (l : ℕ) : ω ∉ edge j i l := by
      intro he
      have hp := parentLive j l ω he.1
      have hi : parent j l ω = i := he.2
      rw [hi] at hp
      exact ho hp
    simp only [Set.indicator_of_notMem (absent _), tsum_zero]
  have cols (j l : ℕ) : p (j + 1) l = ∑' i, c j i l := by
    have cover : live (j + 1) l = ⋃ i, edge j i l := by
      ext ω
      exact ⟨fun hw => Set.mem_iUnion.mpr ⟨parent j l ω, hw, rfl⟩,
        fun hw => by obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw; exact hi.1⟩
    unfold p
    rw [cover]
    refine measure_iUnion ?_ (fun i => edgeMeas j i l)
    intro i k hne
    apply Set.disjoint_left.mpr
    intro ω hi hk
    exact hne (Eq.trans (Eq.symm hi.2) hk.2)
  have pooledChildren := pool_means offspring
  have pooledHours := pool_means cost
  have costs (j i : ℕ) : x j i = ∫⁻ ω in live j i, hours j i ω ∂ν :=
    integral_supported ν (events j i) (hours j i) (zeroOff j i)
  have counts (j : ℕ) : (∑' i, p j i) = ENNReal.ofReal ((q : ℝ) * μ ^ j) := by
    induction j with
    | zero =>
      rw [pow_zero, mul_one, ENNReal.ofReal_natCast]
      calc
        (∑' i, p 0 i) = ∑ i ∈ Finset.range q, p 0 i := by
          apply tsum_eq_sum
          intro i hi
          rw [init, ite_eq_right (mt Finset.mem_range.mpr hi)]
        _ = ∑ _i ∈ Finset.range q, (1 : ℝ≥0∞) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [init, ite_eq_left (Finset.mem_range.mp hi)]
        _ = q := by rw [Finset.sum_const, nsmul_one, Finset.card_range]
    | succ j ih =>
      calc
        (∑' l, p (j + 1) l) = ∑' l, ∑' i, c j i l := tsum_congr (cols j)
        _ = ∑' i, ∑' l, c j i l := ENNReal.tsum_comm
        _ = (∑' i, p j i) * ENNReal.ofReal μ := (tsum_congr (rows j)).trans (pooledChildren j)
        _ = ENNReal.ofReal ((q : ℝ) * μ ^ (j + 1)) := by
          rw [ih, ← ENNReal.ofReal_mul' hμ, pow_succ, mul_assoc]
  let gen (j : ℕ) := ∑' i, x j i
  have mean (j : ℕ) : gen j = ENNReal.ofReal ((q : ℝ) * h * μ ^ j) := by
    calc
      gen j = (∑' i, p j i) * ENNReal.ofReal h := (tsum_congr (costs j)).trans (pooledHours j)
      _ = ENNReal.ofReal ((q : ℝ) * h * μ ^ j) := by
        rw [counts, ← ENNReal.ofReal_mul' hh, mul_right_comm]
  have workMeas (j : ℕ) : Measurable (work j) := by
    unfold work
    simp_rw [ENNReal.tsum_eq_iSup_sum]
    exact .iSup fun s => s.measurable_fun_sum fun i _ => meas j i
  have byGen (j : ℕ) : (∫⁻ ω, work j ω ∂ν) = gen j :=
    lintegral_tsum (f := hours j) fun i => (meas j i).aemeasurable
  have over (f : ℕ → ℕ) :
      (∫⁻ ω, ∑' j, work (f j) ω ∂ν) = ∑' j, gen (f j) := by
    rw [lintegral_tsum (f := fun j => work (f j)) (fun j => (workMeas (f j)).aemeasurable)]
    exact tsum_congr fun j => byGen (f j)
  have allGen : expected = ∑' j, gen j := over id
  have hi : 0 ≤ (q : ℝ) * h := mul_nonneg (Nat.cast_nonneg q) hh
  have first : (gen 0).toReal = (q : ℝ) * h := by
    rw [mean, pow_zero, mul_one, ENNReal.toReal_ofReal hi]
  have geom := hasSum_geometric_of_lt_one hμ hlt
  have total : (∑' j, gen j) = ENNReal.ofReal ((q : ℝ) * h / (1 - μ)) := by
    have hs := geom.mul_left ((q : ℝ) * h)
    calc
      (∑' j, gen j) = ∑' j : ℕ, ENNReal.ofReal ((q : ℝ) * h * μ ^ j) := tsum_congr mean
      _ = ENNReal.ofReal ((q : ℝ) * h / (1 - μ)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hi (pow_nonneg hμ j))
          hs.summable, hs.tsum_eq, ← div_eq_mul_inv]
  have finite : (∑' j, gen j) ≠ ∞ := by rw [total]; exact ENNReal.ofReal_ne_top
  have realTotal : (∑' j, gen j).toReal = (q : ℝ) * h / (1 - μ) := by
    rw [total, ENNReal.toReal_ofReal (div_nonneg hi (sub_nonneg.mpr hlt.le))]
  rw [allGen]
  refine ⟨fun j => (integral_count ν (live j) (events j)).trans (counts j),
    finite, total, ?_, ?_, ?_⟩
  · rw [realTotal, geom.tsum_eq, ← div_eq_mul_inv]
  · rw [byGen, first]
  · rw [over (fun j => j + 1)]
    have split : (∑' j, gen j) = gen 0 + ∑' j, gen (j + 1) :=
      tsum_eq_zero_add' ENNReal.summable
    rw [split, ENNReal.add_ne_top] at finite
    rw [split, ENNReal.toReal_add finite.1 finite.2, first] at realTotal
    exact eq_sub_of_add_eq' realTotal

end ProtectiveWithdrawal.Cards
