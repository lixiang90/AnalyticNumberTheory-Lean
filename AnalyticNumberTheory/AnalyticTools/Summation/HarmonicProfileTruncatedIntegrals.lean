import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicProfileSlopeMoments

/-! # Two exact truncated moments of the harmonic profile difference -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Integrating the right derivative includes the continuous values at all integer cutoffs. -/
theorem integral_harmonicProfileDifferenceSlope {Y : ℝ} (hY : 0 < Y) :
    (∫ t in Ioc 0 Y, harmonicProfileDifferenceSlope t) = harmonicProfileDifference Y := by
  rw [← intervalIntegral.integral_of_le hY.le]
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hY.le
    (continuousOn_harmonicProfileDifference.mono Icc_subset_Ici_self)
    (fun t ht => (hasDerivWithinAt_harmonicProfileDifference ht.1).mono Ioi_subset_Ici_self)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le).2 (harmonicProfileDifferenceSlope_integrable hY).1)
  simpa only [harmonicProfileDifference_of_lt_one (zero_lt_one : (0 : ℝ) < 1), zero_mul, sub_zero] using h

private theorem continuousOn_log_mul_difference :
    ContinuousOn (fun t : ℝ => log t * harmonicProfileDifference t) (Ici 0) := by
  intro t ht
  change 0 ≤ t at ht
  rcases eq_or_lt_of_le ht with rfl | ht'
  · apply continuousWithinAt_Ioi_iff_Ici.mp
    have h₁ := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one
    have h₂ := tendsto_log_mul_rpow_nhdsGT_zero (r := 1/2) (by norm_num)
    have hh := (h₁.mul_const (1/2-eulerMascheroniConstant)).sub (h₂.mul h₂)
    simp only [Real.rpow_one, zero_mul, sub_zero] at hh
    change Tendsto (fun t : ℝ => log t * harmonicProfileDifference t) (𝓝[>] 0) (𝓝 (log 0 * harmonicProfileDifference 0))
    rw [Real.log_zero, zero_mul]
    apply (show Tendsto (fun t : ℝ => log t*t*(1/2-eulerMascheroniConstant) -
      (log t*t^(1/2 : ℝ))*(log t*t^(1/2 : ℝ))) (𝓝[>] 0) (𝓝 0) from hh).congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
    have hp : 0 < t := ht
    have he : t^(1/2 : ℝ)*t^(1/2 : ℝ) = t := by rw [← Real.rpow_add hp]; norm_num
    rw [harmonicProfileDifference_of_lt_one ht']
    nlinarith only [congrArg (fun u : ℝ => log t*log t*u) he]
  · exact (Real.continuousAt_log ht'.ne').continuousWithinAt.mul (continuousOn_harmonicProfileDifference t ht'.le)

/-- The truncated logarithmic moment is log Y times the difference, less the
quadratic profile. In particular its improper limit is determined without
absolute integrability at infinity. -/
theorem integral_log_mul_harmonicProfileDifferenceSlope {Y : ℝ} (hY : 0 < Y) :
    (∫ t in Ioc 0 Y, log t * harmonicProfileDifferenceSlope t) =
      log Y*harmonicProfileDifference Y - quadraticHarmonicProfile Y := by
  let G (t : ℝ) := log t*harmonicProfileDifference t - quadraticHarmonicProfile t
  have hQ : ContinuousOn quadraticHarmonicProfile (Ici 0) := by
    intro t ht
    change 0 ≤ t at ht
    rcases eq_or_lt_of_le ht with rfl | h
    · apply ContinuousAt.continuousWithinAt
      simpa only [ContinuousAt, quadraticHarmonicProfile_of_lt_one (zero_lt_one : (0 : ℝ) < 1),
        neg_zero, zero_mul, sub_zero] using tendsto_quadraticHarmonicProfile_zero
    · exact (hasDerivAt_quadraticHarmonicProfile h).continuousAt.continuousWithinAt
  have hc : ContinuousOn G (Icc 0 Y) := (continuousOn_log_mul_difference.sub hQ).mono Icc_subset_Ici_self
  have hd (t : ℝ) (ht : t ∈ Ioo 0 Y) : HasDerivWithinAt G (log t*harmonicProfileDifferenceSlope t) (Ioi t) t := by
    have hp : 0 < t := ht.1
    apply (((Real.hasDerivAt_log hp.ne').hasDerivWithinAt.mul
      ((hasDerivWithinAt_harmonicProfileDifference hp).mono Ioi_subset_Ici_self)).sub
      (hasDerivAt_quadraticHarmonicProfile hp).differentiableAt.hasDerivAt.hasDerivWithinAt).congr_deriv
    rw [harmonicProfileDifference_eq hp]
    field_simp
    ring
  have hI : IntegrableOn (fun t : ℝ => log t*harmonicProfileDifferenceSlope t) (Ioc 0 Y) :=
    (harmonicProfileDifferenceSlope_integrable hY).2.mono'
      (Real.measurable_log.mul measurable_harmonicProfileDifferenceSlope).aestronglyMeasurable
      (ae_of_all _ (fun t => by rw [Real.norm_eq_abs, abs_mul]))
  rw [← intervalIntegral.integral_of_le hY.le,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hY.le hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hY.le).2 hI)]
  simp [G, quadraticHarmonicProfile]

end AnalyticNumberTheory.AnalyticTools.Summation
