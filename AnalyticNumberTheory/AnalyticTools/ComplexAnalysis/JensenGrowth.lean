import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.JensenCircleMeans

/-! # Growth of the circular logarithmic mean measured by zero counts -/

noncomputable section
open MeasureTheory Set Metric
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The circular mean of log |f| as a function of the radius. -/
def logModulusMean (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
  Real.circleAverage (fun z => Real.log ‖f z‖) c r

/-- Integrability of the ordinary zero count divided by the radius, without a
center correction when the center is regular and nonzero. -/
theorem integrableOn_zeroCount_div {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    IntegrableOn (fun t => (zeroCount f c t : ℝ)/t) (Ioc 0 R) := by
  have h := (zeroCount_integral hR hf.meromorphicOn).1
  have hz := (zeroCount_poleCount_zero (hf c (mem_closedBall_self hR)) hc).1
  simpa [hz] using h

private theorem const_div_integral (a : ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    IntegrableOn (fun t => a/t) (Ioc r R) ∧
    (∫ t in Ioc r R, a/t) = a*Real.log (R/r) := by
  have h : ContinuousOn (fun t => a/t) (Icc r R) :=
    continuousOn_const.div continuousOn_id (fun _ ht => (hr.trans_le ht.1).ne')
  refine ⟨h.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  simp only [div_eq_mul_inv, integral_const_mul]
  rw [← intervalIntegral.integral_of_le hrR, integral_inv_of_pos hr (hr.trans_le hrR), div_eq_mul_inv]

/-- The growth of the logarithmic mean across an annulus lies between the
counts at its two endpoints times the logarithmic width. -/
theorem logModulusMean_sub_bounds {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    (zeroCount f c r : ℝ) * Real.log (R/r) ≤ logModulusMean f c R - logModulusMean f c r ∧
    logModulusMean f c R - logModulusMean f c r ≤ (zeroCount f c R : ℝ) * Real.log (R/r) := by
  have hi := (integrableOn_zeroCount_div (hr.le.trans hrR) hf hc).mono_set
    (Ioc_subset_Ioc_left hr.le)
  obtain ⟨h₁,e₁⟩ := const_div_integral (zeroCount f c r) hr hrR
  obtain ⟨h₂,e₂⟩ := const_div_integral (zeroCount f c R) hr hrR
  unfold logModulusMean
  rw [jensen_annulus hr hrR hf hc, ← e₁, ← e₂]
  constructor
  · refine setIntegral_mono_on h₁ hi measurableSet_Ioc fun t ht => ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (zeroCount_mono ht.1.le (hf.mono (closedBall_subset_closedBall ht.2)))) (hr.trans ht.1).le
  · refine setIntegral_mono_on hi h₂ measurableSet_Ioc fun t ht => ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (zeroCount_mono ht.2 hf)) (hr.trans ht.1).le

/-- The slope with respect to log radius is trapped between the two zero counts. -/
theorem logModulusMean_slope_bounds {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    (logModulusMean f c R - logModulusMean f c r) / Real.log (R/r) ∈
      Icc (zeroCount f c r : ℝ) (zeroCount f c R : ℝ) := by
  have h := Real.log_pos ((one_lt_div hr).mpr hrR)
  exact ⟨(le_div_iff₀ h).mpr (logModulusMean_sub_bounds hr hrR.le hf hc).1,
    (div_le_iff₀ h).mpr (logModulusMean_sub_bounds hr hrR.le hf hc).2⟩

/-- Three-radius inequality for the mean logarithm as a function of log radius. -/
theorem logModulusMean_slope_mono {f : ℂ → ℂ} {c : ℂ} {r t R : ℝ} (hr : 0 < r)
    (hrt : r < t) (htR : t < R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    (logModulusMean f c t - logModulusMean f c r) / Real.log (t/r) ≤
      (logModulusMean f c R - logModulusMean f c t) / Real.log (R/t) :=
  (logModulusMean_slope_bounds hr hrt (hf.mono (closedBall_subset_closedBall htR.le)) hc).2.trans
    (logModulusMean_slope_bounds (hr.trans hrt) htR hf hc).1

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
