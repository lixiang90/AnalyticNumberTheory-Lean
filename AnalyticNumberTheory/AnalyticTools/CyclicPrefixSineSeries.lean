import AnalyticNumberTheory.AnalyticTools.CyclicPrefixSawtooth
import AnalyticNumberTheory.AnalyticTools.PeriodicStepLimits
import AnalyticNumberTheory.ExponentialSums.SawtoothJumpLimits

/-! # Pointwise Fourier approximation of a zero-mean cyclic staircase

Taking averages of the two one-sided limits in the sawtooth identity
and summing the finite harmonic sine approximations gives pointwise
convergence on and off the mesh, with an explicit finite-cutoff error.
-/

noncomputable section

open Filter Finset Function AnalyticNumberTheory.AnalyticTools.Summation
open AnalyticNumberTheory.ExponentialSums AnalyticNumberTheory.DivisorProblems
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

/-- In the symmetric value of the inclusive staircase, each translated sawtooth takes its midpoint value. -/
theorem residueStepMidpoint_cyclicPrefix_eq_sawtooth (F : ZMod q → ℂ) (hz : ∑ a, F a = 0) (y : ℝ) :
    residueStepMidpoint (fun a => cyclicPrefix F (a+1)) y =
      -(∑ a, F a * (a.val : ℂ))/q - ∑ a, F a * (midpointSawtooth (y-(a.val : ℝ)/q) : ℂ) := by
  let r (a : ZMod q) : ℝ := (a.val : ℝ)/q
  let C : ℂ := -(∑ a, F a * (a.val : ℂ))/q
  have hsum := tendsto_finsetSum (univ : Finset (ZMod q)) fun a _ =>
    (tendsto_const_nhds (x := F a)).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_sawtooth_sub_left y (r a)))
  have hl : Tendsto (residueStep (fun a => cyclicPrefix F (a+1))) (𝓝[<] y)
      (𝓝 (C - ∑ a, F a * ((2*midpointSawtooth (y-r a)-sawtooth (y-r a) : ℝ) : ℂ))) := by
    exact ((tendsto_const_nhds (x := C)).sub hsum).congr fun t =>
      (residueStep_cyclicPrefix_eq_sawtooth F hz t).symm
  have hsplit : (∑ a, F a * ((2*midpointSawtooth (y-r a)-sawtooth (y-r a) : ℝ) : ℂ)) =
      2*(∑ a, F a * (midpointSawtooth (y-r a) : ℂ)) - ∑ a, F a * (sawtooth (y-r a) : ℂ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    push_cast
    ring
  rw [residueStepMidpoint, leftLim_eq_of_tendsto hl,
    rightLim_eq_of_tendsto (tendsto_residueStep_right _ y), residueStep_cyclicPrefix_eq_sawtooth F hz y, hsplit]
  dsimp only [C, r]
  ring

/-- Approximate the inclusive cyclic staircase by replacing its sawteeth by the first H sine harmonics. -/
def cyclicPrefixSineApprox (F : ZMod q → ℂ) (H : ℕ) (y : ℝ) : ℂ :=
  -(∑ a, F a * (a.val : ℂ))/q + ∑ a, F a * (sawtoothSineSum H (y-(a.val : ℝ)/q) : ℂ)

/-- Ordered sine approximations converge to the mean of the two actual one-sided limits at every point. -/
theorem tendsto_cyclicPrefixSineApprox (F : ZMod q → ℂ) (hz : ∑ a, F a = 0) (y : ℝ) :
    Tendsto (fun H => cyclicPrefixSineApprox F H y) atTop
      (𝓝 (residueStepMidpoint (fun a => cyclicPrefix F (a+1)) y)) := by
  rw [residueStepMidpoint_cyclicPrefix_eq_sawtooth F hz]
  have hsum := tendsto_finsetSum (univ : Finset (ZMod q)) fun a _ =>
    (tendsto_const_nhds (x := F a)).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_sawtoothSineSum (y-(a.val : ℝ)/q)))
  simpa only [cyclicPrefixSineApprox, Function.comp_apply, Complex.ofReal_neg, mul_neg,
    sum_neg_distrib, sub_eq_add_neg] using
    (tendsto_const_nhds (x := -(∑ a, F a * (a.val : ℂ))/q)).add hsum

/-- The finite approximation error is the sum of the translated scalar sine errors, including coincident grid points. -/
theorem cyclicPrefixSineApprox_sub_midpoint_eq_sum (F : ZMod q → ℂ) (hz : ∑ a, F a = 0)
    (H : ℕ) (y : ℝ) :
    cyclicPrefixSineApprox F H y-residueStepMidpoint (fun a => cyclicPrefix F (a+1)) y =
      ∑ a, F a * ((midpointSawtooth (y-(a.val : ℝ)/q)+sawtoothSineSum H (y-(a.val : ℝ)/q) : ℝ) : ℂ) := by
  rw [cyclicPrefixSineApprox, residueStepMidpoint_cyclicPrefix_eq_sawtooth F hz]
  simp only [Complex.ofReal_add, mul_add, sum_add_distrib]
  ring

/-- For finite cutoff H the error is controlled separately by the distances to the translated jumps. -/
theorem norm_cyclicPrefixSineApprox_sub_midpoint_le (F : ZMod q → ℂ) (hz : ∑ a, F a = 0)
    (H : ℕ) (y : ℝ) :
    ‖cyclicPrefixSineApprox F H y-residueStepMidpoint (fun a => cyclicPrefix F (a+1)) y‖ ≤
      ∑ a, ‖F a‖ * (6/(1+(H : ℝ)*distToInt (y-(a.val : ℝ)/q))) := by
  rw [cyclicPrefixSineApprox_sub_midpoint_eq_sum F hz]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_midpointSawtooth_add_sineSum_le H _) (norm_nonneg _)

end AnalyticNumberTheory.AnalyticTools
