import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticHarmonicDerivative
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The secondary term in the quadratically weighted harmonic sum -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The difference after the logarithm, constant term, and reciprocal term
have been removed from the quadratic harmonic sum. -/
def quadraticHarmonicRemainder (y : ℝ) :=
  quadraticHarmonicSum y - log y - (eulerMascheroniConstant-3/2) - y⁻¹

/-- The derivative of the remainder is a nonnegative periodic numerator
divided by the cube of the argument. -/
theorem hasDerivAt_quadraticHarmonicRemainder {y : ℝ} (hy : 0 < y) :
    HasDerivAt quadraticHarmonicRemainder
      ((y-⌊y⌋₊)*(1-(y-⌊y⌋₊))/y^3) y := by
  have H := (((hasDerivAt_quadraticHarmonicSum hy).sub (Real.hasDerivAt_log hy.ne')).sub_const
    (eulerMascheroniConstant-3/2)).sub (hasDerivAt_inv hy.ne')
  convert H using 1
  · rfl
  · field_simp
    ring

/-- The exact smoothed harmonic expansion has error at most 1/(2y²)
for every y > 0. Its derivative is integrable out to infinity. -/
theorem abs_quadraticHarmonicRemainder_le {y : ℝ} (hy : 0 < y) :
    |quadraticHarmonicRemainder y| ≤ 1/(2*y^2) := by
  let D (t : ℝ) := (t-⌊t⌋₊)*(1-(t-⌊t⌋₊))/t^3
  have hlim : Tendsto quadraticHarmonicRemainder atTop (𝓝 0) := by
    change Tendsto (fun t : ℝ => quadraticHarmonicSum t-log t-(eulerMascheroniConstant-3/2)-t⁻¹) atTop (𝓝 0)
    simpa only [sub_self, sub_zero] using
      (tendsto_quadraticHarmonicSum_sub_log.sub_const (eulerMascheroniConstant-3/2)).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hd (t : ℝ) (ht : t ∈ Ici y) : HasDerivAt quadraticHarmonicRemainder (D t) t :=
    hasDerivAt_quadraticHarmonicRemainder (hy.trans_le ht)
  have hfrac {t : ℝ} (ht : 0 < t) : 0 ≤ t-(⌊t⌋₊ : ℝ) ∧ t-(⌊t⌋₊ : ℝ) ≤ 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ht.le), by linarith only [Nat.lt_floor_add_one t]⟩
  have hpos (t : ℝ) (ht : t ∈ Ioi y) : 0 ≤ D t := by
    have hp := hy.trans ht
    obtain ⟨ha,hb⟩ := hfrac hp
    exact div_nonneg (mul_nonneg ha (sub_nonneg.mpr hb)) (by positivity)
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim
  have hnon : 0 ≤ ∫ t in Ioi y, D t := setIntegral_nonneg measurableSet_Ioi hpos
  rw [hI, zero_sub] at hnon
  rw [abs_of_nonpos (by linarith), ← zero_sub (quadraticHarmonicRemainder y), ← hI]
  apply (setIntegral_mono_on hi (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hy)
    measurableSet_Ioi ?_).trans_eq
  · rw [integral_Ioi_rpow_of_lt (by norm_num) hy]
    norm_num [Real.rpow_neg, hy.le]
    ring
  · intro t ht
    have hp := hy.trans ht
    obtain ⟨ha,hb⟩ := hfrac hp
    rw [Real.rpow_neg hp.le]
    norm_num
    change (t-↑⌊t⌋₊)*(1-(t-↑⌊t⌋₊))/t^3 ≤ (t^3)⁻¹
    rw [← one_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith only [sq_nonneg (t-(⌊t⌋₊ : ℝ)), hb]

end AnalyticNumberTheory.AnalyticTools.Summation
