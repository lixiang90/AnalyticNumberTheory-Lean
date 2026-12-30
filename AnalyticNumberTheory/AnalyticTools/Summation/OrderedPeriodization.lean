import AnalyticNumberTheory.AnalyticTools.Summation.PoissonSecondDerivative
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Lattice sums with independent endpoints for translates of an improper integral -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology FourierTransform
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Lattice samples in a finite interval with moving shift x. -/
def latticePartialSum (f : ℝ → ℂ) (p : ℤ × ℤ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc p.1 p.2, f (n+x)

/-- The limit of the lattice sums as the two endpoints tend independently
to infinity. Use the accompanying convergence lemmas before evaluating it. -/
def orderedPeriodization (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  limUnder (atBot ×ˢ atTop) (fun p => latticePartialSum f p x)

variable {f g h : ℝ → ℂ} {L R : ℂ}

/-- Translation changes the two one-sided integrals by opposite amounts,
and preserves the hypotheses for improper Fourier inversion. -/
theorem ImproperFourierHypotheses.translate (H : ImproperFourierHypotheses f g h L R) (x : ℝ) :
    ImproperFourierHypotheses (fun t => f (t+x)) (fun t => g (t+x)) (fun t => h (t+x))
      (L + ∫ t in (0:ℝ)..x, f t) (R - ∫ t in (0:ℝ)..x, f t) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (H.first t).continuousAt
  refine ⟨?_,?_,H.continuous.comp (continuous_id.add continuous_const),
    (measurePreserving_add_right volume x).integrable_comp_of_integrable H.integrable,?_,?_⟩
  · exact fun t => (H.first (t+x)).comp_add_const t x
  · exact fun t => (H.second (t+x)).comp_add_const t x
  · apply ((H.left.comp (tendsto_atBot_add_const_right atBot x tendsto_id)).add_const _).congr
    intro a
    rw [intervalIntegral.integral_comp_add_right,zero_add]
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  · apply ((H.right.comp (tendsto_atTop_add_const_right atTop x tendsto_id)).sub_const _).congr
    intro b
    rw [intervalIntegral.integral_comp_add_right,zero_add]
    exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x (b+x))).symm

/-- Convergence of the shifted lattice sum at every real shift. -/
theorem tendsto_orderedPeriodization (H : ImproperFourierHypotheses f g h L R) (x : ℝ) :
    Tendsto (fun p => latticePartialSum f p x) (atBot ×ˢ atTop) (𝓝 (orderedPeriodization f x)) := by
  have ht := poisson_summation_two_cutoffs (H.translate x)
  unfold orderedPeriodization latticePartialSum
  rw [ht.limUnder_eq]
  exact ht

/-- Convergence of the shifted derivative sum at every real shift. -/
theorem tendsto_orderedPeriodization_derivative (H : ImproperFourierHypotheses f g h L R) (x : ℝ) :
    Tendsto (fun p => latticePartialSum g p x) (atBot ×ˢ atTop) (𝓝 (orderedPeriodization g x)) := by
  have ht := tendsto_derivative_integerSum (H.translate x)
    (tendsto_fst : Tendsto Prod.fst ((atBot : Filter ℤ) ×ˢ (atTop : Filter ℤ)) atBot)
    tendsto_snd
  unfold orderedPeriodization latticePartialSum
  rw [ht.limUnder_eq]
  exact ht

/-- When the lattice sum is absolutely convergent, independent cutoffs
give the unconditional sum. -/
theorem orderedPeriodization_eq_tsum (f : ℝ → ℂ) (x : ℝ)
    (hs : Summable (fun n : ℤ => f (n+x))) :
    orderedPeriodization f x = ∑' n : ℤ, f (n+x) :=
  (hs.hasSum.comp Finset.tendsto_Ioc_atBot_prod_atTop).limUnder_eq

end AnalyticNumberTheory.AnalyticTools.Summation
