import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticHarmonicRemainder
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # The dilation kernel for the quadratic harmonic error -/

noncomputable section
open Real Filter Set
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Multiplying the centered quadratic harmonic sum by its cutoff produces
a kernel of mass one after differentiation. -/
def quadraticHarmonicProfile (y : ℝ) := y*(quadraticHarmonicSum y - log y - (eulerMascheroniConstant-3/2))

private theorem one_add_remainder {y : ℝ} (hy : 0 < y) :
    quadraticHarmonicProfile y = 1 + y*quadraticHarmonicRemainder y := by
  unfold quadraticHarmonicProfile quadraticHarmonicRemainder
  field_simp
  ring

/-- The derivative in terms of the signed second-order remainder and the
fractional part of the moving endpoint. -/
theorem hasDerivAt_quadraticHarmonicProfile {y : ℝ} (hy : 0 < y) :
    HasDerivAt quadraticHarmonicProfile
      (quadraticHarmonicRemainder y + (y-⌊y⌋₊)*(1-(y-⌊y⌋₊))/y^2) y := by
  have h := ((hasDerivAt_id y).mul (hasDerivAt_quadraticHarmonicRemainder hy)).const_add 1
  have hh : quadraticHarmonicProfile =ᶠ[𝓝 y] fun t => 1 + t*quadraticHarmonicRemainder t := by
    filter_upwards [lt_mem_nhds hy] with t ht
    exact one_add_remainder ht
  apply (h.congr_of_eventuallyEq hh).congr_deriv
  dsimp only [id]
  field_simp

/-- Below the first index the profile is an elementary logarithmic function. -/
theorem quadraticHarmonicProfile_of_lt_one {y : ℝ} (hy : y < 1) :
    quadraticHarmonicProfile y = -y*log y - y*(eulerMascheroniConstant-3/2) := by
  simp only [quadraticHarmonicProfile, quadraticHarmonicSum, Nat.floor_eq_zero.mpr hy]
  simp
  ring

/-- At the origin the dilation kernel tends to zero. -/
theorem tendsto_quadraticHarmonicProfile_zero : Tendsto quadraticHarmonicProfile (𝓝 0) (𝓝 0) := by
  have H := (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).neg.sub
    (continuousAt_id.mul_const (eulerMascheroniConstant-3/2))
  have h : Tendsto (fun t : ℝ => -(t*log t) - t*(eulerMascheroniConstant-3/2)) (𝓝 0) (𝓝 0) := by
    simpa [id, Pi.sub_def, Pi.neg_def] using H.tendsto
  apply h.congr'
  filter_upwards [gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
  rw [quadraticHarmonicProfile_of_lt_one ht]
  ring

/-- At infinity the dilation kernel tends to one. -/
theorem tendsto_quadraticHarmonicProfile_atTop : Tendsto quadraticHarmonicProfile atTop (𝓝 1) := by
  have hh : Tendsto (fun t : ℝ => t*quadraticHarmonicRemainder t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_inv_atTop_zero (𝕜 := ℝ)).div_const 2 |> (by simpa using ·))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (abs_quadraticHarmonicRemainder_le ht) ht.le).trans_eq (by field_simp)
  have h := hh.const_add 1
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (one_add_remainder ht).symm

/-- The differentiated kernel decays at least quadratically for positive arguments. -/
theorem abs_deriv_quadraticHarmonicProfile_le {y : ℝ} (hy : 0 < y) :
    |deriv quadraticHarmonicProfile y| ≤ 2/y^2 := by
  rw [(hasDerivAt_quadraticHarmonicProfile hy).deriv]
  let u := y - (⌊y⌋₊ : ℝ)
  have hu₀ : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le hy.le)
  have hu₁ : u ≤ 1 := by dsimp [u]; linarith only [Nat.lt_floor_add_one y]
  have hq : 0 ≤ u*(1-u)/y^2 := div_nonneg (mul_nonneg hu₀ (sub_nonneg.mpr hu₁)) (sq_nonneg _)
  have hq' : u*(1-u)/y^2 ≤ 1/y^2 := div_le_div_of_nonneg_right (by nlinarith only [hu₁,sq_nonneg u]) (sq_nonneg _)
  exact (abs_add_le _ _).trans ((add_le_add (abs_quadraticHarmonicRemainder_le hy)
    ((abs_of_nonneg hq).le.trans hq')).trans (by field_simp; linarith))

/-- On the first unit interval the derivative has only a logarithmic singularity. -/
theorem deriv_quadraticHarmonicProfile_of_lt_one {y : ℝ} (hy : 0 < y) (hy' : y < 1) :
    deriv quadraticHarmonicProfile y = -log y - (eulerMascheroniConstant-3/2) - 1 := by
  rw [(hasDerivAt_quadraticHarmonicProfile hy).deriv]
  simp [quadraticHarmonicRemainder, quadraticHarmonicSum, Nat.floor_eq_zero.mpr hy']
  field_simp
  ring

end AnalyticNumberTheory.AnalyticTools.Summation
