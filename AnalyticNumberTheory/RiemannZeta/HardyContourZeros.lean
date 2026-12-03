import AnalyticNumberTheory.RiemannZeta.HardyCompletionMoment
import AnalyticNumberTheory.RiemannZeta.FirstMomentContour
import AnalyticNumberTheory.AnalyticTools.RealIntegralSign

/-! # A contour proof of infinitely many critical-line zeros -/

noncomputable section

open Complex Real Set MeasureTheory Filter
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.RiemannZeta

/-- On a zero-free dyadic critical-line segment the first absolute moment
would be O(T^(7/8)). Its exponent is the sum of the gamma comparison cost
1/4 and the signed contour bound 5/8. -/
theorem integral_norm_zeta_le_of_zero_free_critical_interval :
    ∃ B : ℝ, 0 < B ∧ ∀ {T : ℝ}, 2 ≤ T →
      (∀ t ∈ Icc T (2 * T), riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) →
      (∫ t : ℝ in T..(2 * T), ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖) ≤ B * T ^ (7 / 8 : ℝ) := by
  obtain ⟨c, _, hc, _, H⟩ := hardyCompletedZeta_critical_profile
  obtain ⟨D, hD, hd⟩ := norm_integral_hardyCompletedZeta_critical
  let K := (3 : ℝ) ^ (1 / 4 : ℝ) / c
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * D, by positivity, fun {T} hT hne => ?_⟩
  have hT₀ : 0 < T := by linarith
  have hab : T ≤ 2 * T := by linarith
  let F (t : ℝ) := hardyCompletedZeta (1 / 2 + (t : ℂ) * I)
  let Z (t : ℝ) := riemannZeta (1 / 2 + (t : ℂ) * I)
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t =>
    (differentiableAt_hardyCompletedZeta (by intro h; have hr := congrArg Complex.re h; norm_num at hr)
      (by intro h; have hr := congrArg Complex.re h; norm_num at hr)).continuousAt.comp
      (show ContinuousAt (fun y : ℝ => 1 / 2 + (y : ℂ) * I) t by fun_prop)
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun t =>
    (differentiableAt_riemannZeta (by intro h; have hr := congrArg Complex.re h; norm_num at hr)).continuousAt.comp
      (show ContinuousAt (fun y : ℝ => 1 / 2 + (y : ℂ) * I) t by fun_prop)
  have pointwise (t : ℝ) (ht : t ∈ Icc T (2 * T)) :
      ‖Z t‖ ≤ (K * T ^ (1 / 4 : ℝ)) * ‖F t‖ := by
    have ht₀ := hT₀.trans_le ht.1
    have hh := (H t ht₀.le).1
    rw [Real.rpow_neg (by linarith : 0 ≤ 1 + t)] at hh
    have hP := Real.rpow_pos_of_pos (by linarith : 0 < 1 + t) (1 / 4 : ℝ)
    have hq : c * ‖Z t‖ ≤ (1 + t) ^ (1 / 4 : ℝ) * ‖F t‖ := by
      rw [mul_comm ((1 + t) ^ (1 / 4 : ℝ))]
      apply (div_le_iff₀ hP).mp
      simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, Z, F] using hh
    have hp := Real.rpow_le_rpow (by linarith : 0 ≤ 1 + t) (by linarith [ht.2] : 1 + t ≤ 3 * T)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hT₀.le] at hp
    dsimp only [K]
    rw [show (3 : ℝ) ^ (1 / 4 : ℝ) / c * T ^ (1 / 4 : ℝ) * ‖F t‖ =
      ((3 : ℝ) ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) * ‖F t‖) / c by ring]
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    exact hq.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have hf_real (t : ℝ) : (F t).im = 0 := by
    change (hardyCompletedZeta (1 / 2 + (t : ℂ) * I)).im = 0
    rw [hardyCompletedZeta_critical]
    rfl
  have hf_ne (t : ℝ) (ht : t ∈ Icc T (2 * T)) : F t ≠ 0 := by
    intro he
    have hx := pointwise t ht
    rw [he, norm_zero, mul_zero] at hx
    exact hne t ht (norm_le_zero_iff.mp hx)
  have hsign := integral_norm_eq_norm_integral_of_real_nonvanishing hab hF.continuousOn
    (fun t _ => hf_real t) hf_ne
  calc
    _ ≤ ∫ t : ℝ in T..(2 * T), (K * T ^ (1 / 4 : ℝ)) * ‖F t‖ :=
      intervalIntegral.integral_mono_on hab (hZ.norm.intervalIntegrable ..)
        ((continuous_const.mul hF.norm).intervalIntegrable ..) pointwise
    _ = K * T ^ (1 / 4 : ℝ) * ‖∫ t : ℝ in T..(2 * T), F t‖ := by
      rw [intervalIntegral.integral_const_mul, hsign]
    _ ≤ K * T ^ (1 / 4 : ℝ) * (D * T ^ (5 / 8 : ℝ)) := mul_le_mul_of_nonneg_left (hd hT) (by positivity)
    _ = _ := by rw [show (7 / 8 : ℝ) = 1 / 4 + 5 / 8 by norm_num, Real.rpow_add hT₀]; ring

/-- Every sufficiently high dyadic interval contains a critical-line zero.
This proof compares two contour shifts, one for zeta and one for its
exponentially normalized completion. -/
theorem eventually_critical_zero_by_completed_contour :
    ∀ᶠ T : ℝ in atTop, ∃ t ∈ Icc T (2 * T), riemannZeta (1 / 2 + (t : ℂ) * I) = 0 := by
  obtain ⟨B, hB, hb⟩ := integral_norm_zeta_le_of_zero_free_critical_interval
  obtain ⟨D, hD, hd⟩ := criticalFirstMoment_dyadic_quarter
  filter_upwards [eventually_ge_atTop (2 : ℝ), (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually_gt_atTop (B + D)] with T hT hlarge
  by_contra! hzero
  have hT₀ : 0 < T := by linarith
  let V := ∫ t : ℝ in T..(2 * T), riemannZeta (1 / 2 + (t : ℂ) * I)
  have h₁ : ‖V‖ ≤ B * T ^ (7 / 8 : ℝ) :=
    (intervalIntegral.norm_integral_le_integral_norm (by linarith : T ≤ 2 * T)).trans (hb hT hzero)
  have h₂ : ‖V - (T : ℂ)‖ ≤ D * T ^ (1 / 4 : ℝ) := hd hT
  have hlow := norm_sub_norm_le (T : ℂ) V
  rw [Complex.norm_real, Real.norm_of_nonneg hT₀.le, norm_sub_rev] at hlow
  have hcmp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T)
    (by norm_num : (1 / 4 : ℝ) ≤ 7 / 8)) hD.le
  have hbig := mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hT₀ (7 / 8 : ℝ))
  rw [← Real.rpow_add hT₀, show (1 / 8 : ℝ) + 7 / 8 = 1 by norm_num, Real.rpow_one] at hbig
  linarith only [h₁, h₂, hlow, hcmp, hbig]

/-- Infinitely many positive ordinates on the critical line are zeros of
zeta, by the signed moment of the normalized completion. -/
theorem infinite_critical_zeros_by_completed_contour :
    {t : ℝ | 0 < t ∧ riemannZeta (1 / 2 + (t : ℂ) * I) = 0}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨T, hT, hlarge⟩ := (eventually_critical_zero_by_completed_contour.and (eventually_gt_atTop (max 0 a))).exists
  obtain ⟨t, ht, hz⟩ := hT
  exact ⟨t, ⟨(le_max_left ..).trans_lt (hlarge.trans_le ht.1), hz⟩,
    (le_max_right ..).trans_lt (hlarge.trans_le ht.1)⟩

end AnalyticNumberTheory.RiemannZeta
