module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace ProtectiveWithdrawal.Cards

open MeasureTheory
open scoped ENNReal

/-- On a probability space, reviews have measurable occurrence events,
nonnegative hours vanishing off those events, and one assigned live parent
per follow-up. For each of hours and offspring, assume a common
mean per review, either by label conditional on occurrence or pooled within
each generation with occurrence probabilities as weights. Compute expected
generation sizes and total work, including initial and later portions (§6). -/
def T_work_process : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (q : ℕ) (h μ : ℝ), 0 ≤ h → 0 ≤ μ → μ < 1 →
    ∀ (live : ℕ → ℕ → Set Ω) (hours : ℕ → ℕ → Ω → ℝ≥0∞)
      (parent : ℕ → ℕ → Ω → ℕ),
      (∀ j i, MeasurableSet (live j i)) →
      (∀ i, live 0 i = if i < q then Set.univ else ∅) →
      (∀ j i, Measurable (hours j i)) →
      (∀ j i ω, ω ∉ live j i → hours j i ω = 0) →
      (∀ j l, Measurable (parent j l)) →
      (∀ j l ω, ω ∈ live (j + 1) l → ω ∈ live j (parent j l ω)) →
      let edge (j i l : ℕ) := live (j + 1) l ∩ {ω | parent j l ω = i}
      ((∀ j i, (∫⁻ ω in live j i, hours j i ω ∂ν) = ν (live j i) * ENNReal.ofReal h) ∨
        (∀ j, (∑' i, ∫⁻ ω in live j i, hours j i ω ∂ν) =
          (∑' i, ν (live j i)) * ENNReal.ofReal h)) →
      ((∀ j i, (∫⁻ ω in live j i, ∑' l, (edge j i l).indicator (1 : Ω → ℝ≥0∞) ω ∂ν) =
          ν (live j i) * ENNReal.ofReal μ) ∨
        (∀ j, (∑' i, ∫⁻ ω in live j i, ∑' l, (edge j i l).indicator (1 : Ω → ℝ≥0∞) ω ∂ν) =
          (∑' i, ν (live j i)) * ENNReal.ofReal μ)) →
      let work (j : ℕ) (ω : Ω) := ∑' i, hours j i ω
      let expected := ∫⁻ ω, ∑' j, work j ω ∂ν
      (∀ j, (∫⁻ ω, ∑' i, (live j i).indicator (1 : Ω → ℝ≥0∞) ω ∂ν) =
        ENNReal.ofReal ((q : ℝ) * μ ^ j)) ∧
      expected ≠ ∞ ∧
      expected = ENNReal.ofReal ((q : ℝ) * h / (1 - μ)) ∧
      expected.toReal = (q : ℝ) * h * ∑' j : ℕ, μ ^ j ∧
      (∫⁻ ω, work 0 ω ∂ν).toReal = (q : ℝ) * h ∧
      (∫⁻ ω, ∑' j : ℕ, work (j + 1) ω ∂ν).toReal =
        (q : ℝ) * h / (1 - μ) - (q : ℝ) * h

end ProtectiveWithdrawal.Cards
