import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.NormalizedJensen
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-! # Individual logarithmic factors and the zero-pole decomposition of Jensen's mean -/

noncomputable section
open MeasureTheory Set Metric MeromorphicOn
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The mean logarithmic distance to a point, including the boundary case.
For a point outside the disk, the mean is the logarithm of the distance to its center. -/
theorem circleAverage_log_distance (a c : ℂ) {R : ℝ} (hR : 0 < R) :
    Real.circleAverage (fun z => Real.log ‖z-a‖) c R = Real.log (max R ‖c-a‖) := by
  rcases le_total ‖c-a‖ R with h|h
  · rw [max_eq_left h]
    apply circleAverage_log_norm_sub_const_of_mem_closedBall
    rwa [mem_closedBall, dist_eq_norm, norm_sub_rev, abs_of_pos hR]
  · have hpos := hR.trans_le h
    have hle : 1 ≤ |R⁻¹ * ‖c-a‖| := by
      rw [abs_of_pos (by positivity), le_inv_mul_iff₀ hR]
      simpa using h
    rw [max_eq_right h, circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne',
      Real.posLog_eq_log hle, Real.log_mul (inv_ne_zero hR.ne') hpos.ne', Real.log_inv]
    ring

/-- The singular logarithmic sine integral in normalized form, used when
a point lies on the circle of integration. -/
theorem mean_log_sin_half_period :
    (2/Real.pi) * (∫ t in (0:ℝ)..Real.pi/2, Real.log (Real.sin t)) = -Real.log 2 := by
  rw [integral_log_sin_zero_pi_div_two]
  field_simp [Real.pi_pos.ne']

/-- The mean of log |f(z)/f(c)| is the logarithmic sum over zeros minus
the corresponding sum over poles, with nonnegative multiplicities on both sides. -/
theorem jensen_formula_zero_sub_pole_sum {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : MeromorphicOn f (closedBall c R)) (ha : AnalyticAt ℂ f c) (hc : f c ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖f z / f c‖) c R =
      (∑ᶠ z, ((divisor f (closedBall c R) z).toNat : ℝ) * Real.log (R/‖c-z‖)) -
      (∑ᶠ z, ((-divisor f (closedBall c R) z).toNat : ℝ) * Real.log (R/‖c-z‖)) := by
  obtain ⟨hz,he⟩ := zeroCount_integral hR.le hf
  obtain ⟨hp,hp'⟩ := poleCount_integral hR.le hf
  obtain ⟨hz0,hp0⟩ := zeroCount_poleCount_zero ha hc
  simp only [hz0, hp0, Nat.cast_zero, sub_zero] at hz he hp hp'
  rw [jensen_formula_ratio_radial hR hf ha hc, ← he, ← hp', ← integral_sub hz hp]
  simp only [sub_div]

/-- For a holomorphic function the normalized logarithmic mean is nonnegative. -/
theorem jensen_normalized_nonneg {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    0 ≤ Real.circleAverage (fun z => Real.log ‖f z / f c‖) c R := by
  rw [jensen_formula_ratio_analytic hR hf hc]
  refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
  exact div_nonneg (Nat.cast_nonneg _) ht.1.le

/-- Growth of the logarithmic mean across a closed annulus, in terms of
all zeros of the nested disks. Zeros on either bounding circle are allowed. -/
theorem jensen_annulus {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖f z‖) c R -
      Real.circleAverage (fun z => Real.log ‖f z‖) c r =
        ∫ t in Ioc r R, (zeroCount f c t : ℝ)/t := by
  have hR := hr.trans_le hrR
  have hi := (zeroCount_integral hR.le hf.meromorphicOn).1
  have hz0 := (zeroCount_poleCount_zero (hf c (mem_closedBall_self hR.le)) hc).1
  simp only [hz0, Nat.cast_zero, sub_zero] at hi
  rw [jensen_formula_radial_analytic hR hf hc,
    jensen_formula_radial_analytic hr (hf.mono (closedBall_subset_closedBall hrR)) hc,
    add_sub_add_right_eq_sub]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (f := fun t => (zeroCount f c t : ℝ)/t)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
      (hi.mono_set (Ioc_subset_Ioc_right hrR)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrR).mpr
      (hi.mono_set (Ioc_subset_Ioc_left hr.le)))
  rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hrR,
    intervalIntegral.integral_of_le hR.le] at h
  linarith

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
