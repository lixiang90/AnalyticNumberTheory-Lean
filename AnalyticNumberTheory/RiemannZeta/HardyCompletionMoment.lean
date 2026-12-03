import AnalyticNumberTheory.RiemannZeta.HardyGammaVerticalPhase
import AnalyticNumberTheory.RiemannZeta.HardyPowerIntegrals
import AnalyticNumberTheory.RiemannZeta.HardyCompletedStrip
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleInterpolation

/-! # The signed first moment of the normalized completion by a right contour shift -/

noncomputable section

open Complex Real Set MeasureTheory
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.RiemannZeta

/-- On the line Re s=5/4 the vertical integral of the normalized completion
is O(T^(5/8)). The powers 1/8 and 1/2 come respectively from the gamma
amplitude and stationary-phase cancellation. -/
theorem norm_integral_hardyCompletedZeta_right :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
      ‖∫ t : ℝ in T..(2 * T), hardyCompletedZeta (5 / 4 + (t : ℂ) * I)‖ ≤ C * T ^ (5 / 8 : ℝ) := by
  obtain ⟨K, hK, hk⟩ := norm_hardyGammaFactor_sub_main (by norm_num : (0 : ℝ) < 5 / 4)
  obtain ⟨B, hB, hb⟩ := norm_integral_hardyPowerWave_zeta (by norm_num : (1 : ℝ) < 5 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 8)
  let A := hardyGammaAmplitude (5 / 4)
  have hA : 0 < A := hardyGammaAmplitude_pos _
  let D := 5 * K * A * (2 : ℝ) ^ (1 / 8 : ℝ)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨A * B + D, by positivity, fun {T} hT => ?_⟩
  have hT₀ : 0 < T := by linarith
  have hab : T ≤ 2 * T := by linarith
  let Z (t : ℝ) := riemannZeta (5 / 4 + (t : ℂ) * I)
  let F (t : ℝ) := hardyCompletedZeta (5 / 4 + (t : ℂ) * I)
  let M (t : ℝ) := (A : ℂ) * (hardyPowerWave (1 / 8) t * Z t)
  have hZ (t : ℝ) : ‖Z t‖ ≤ 5 := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, show (5 / 4 : ℝ) / (5 / 4 - 1) = 5 by norm_num]
      using norm_riemannZeta_le_of_one_lt_re (by norm_num : (1 : ℝ) < 5 / 4) t
  have hdiff (t : ℝ) (ht : t ∈ Icc T (2 * T)) : ‖F t - M t‖ ≤ D * T ^ (1 / 8 : ℝ) / T := by
    have ht₀ := hT₀.trans_le ht.1
    have H := hk (t := t) (hT.trans ht.1)
    norm_num only [show (5 / 4 : ℝ) / 2 - 1 / 2 = 1 / 8 by norm_num, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_mul] at H
    have hq := div_le_div_of_nonneg_left hK.le hT₀ ht.1
    have hp := Real.rpow_le_rpow ht₀.le ht.2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hT₀.le] at hp
    dsimp only [F, M, hardyPowerWave]
    rw [hardyCompletedZeta_eq_gamma_mul_zeta (by norm_num : 0 < ((5 / 4 : ℂ) + (t : ℂ) * I).re)]
    change ‖hardyGammaFactor (5 / 4 + (t : ℂ) * I) * Z t -
      (A : ℂ) * ((((t ^ (1 / 8 : ℝ) : ℝ) : ℂ) * _) * Z t)‖ ≤ _
    rw [← mul_assoc (A : ℂ), ← mul_assoc (A : ℂ), ← sub_mul, norm_mul]
    apply (mul_le_mul H (hZ t) (norm_nonneg _) (by positivity [hardyGammaAmplitude_pos (5 / 4)])).trans
    calc
      _ ≤ (K / T) * (A * ((2 : ℝ) ^ (1 / 8 : ℝ) * T ^ (1 / 8 : ℝ))) * 5 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hq (mul_le_mul_of_nonneg_left hp hA.le)
          (by positivity) (by positivity)) (by norm_num)
      _ = _ := by dsimp only [D]; ring
  have hF : ContinuousOn F (Icc T (2 * T)) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact (differentiableAt_hardyCompletedZeta (by intro h; have hr := congrArg Complex.re h; norm_num at hr)
      (by intro h; have hr := congrArg Complex.re h; norm_num at hr)).continuousAt.comp
      (show ContinuousAt (fun y : ℝ => 5 / 4 + (y : ℂ) * I) t by fun_prop)
  have hZc : ContinuousOn Z (Icc T (2 * T)) := by
    intro t _
    exact ((differentiableAt_riemannZeta (by intro h; have hr := congrArg Complex.re h; norm_num at hr)).continuousAt.comp
      (show ContinuousAt (fun y : ℝ => 5 / 4 + (y : ℂ) * I) t by fun_prop)).continuousWithinAt
  have hw : ContinuousOn (hardyPowerWave (1 / 8)) (Icc T (2 * T)) :=
    fun t ht => (continuousAt_hardyPowerWave (1 / 8) (hT₀.trans_le ht.1)).continuousWithinAt
  have hM : ContinuousOn M (Icc T (2 * T)) := continuousOn_const.mul (hw.mul hZc)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := 2 * T)
    (f := fun t => F t - M t) (C := D * T ^ (1 / 8 : ℝ) / T)
    (fun t ht => hdiff t (Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht)))
  rw [intervalIntegral.integral_sub (hF.intervalIntegrable_of_Icc hab) (hM.intervalIntegrable_of_Icc hab),
    show 2 * T - T = T by ring, abs_of_pos hT₀, div_mul_cancel₀ _ hT₀.ne'] at he
  have hmm : ‖∫ t in T..(2 * T), M t‖ ≤ A * B * T ^ (5 / 8 : ℝ) := by
    dsimp only [M]
    rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA.le
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, show (1 / 8 : ℝ) + 1 / 2 = 5 / 8 by norm_num] using hb hT₀
  have hcmp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith : 1 ≤ T) (by norm_num : (1 / 8 : ℝ) ≤ 5 / 8)) hD.le
  change ‖∫ t in T..(2 * T), F t‖ ≤ _
  linarith only [norm_sub_norm_le (∫ t in T..(2 * T), F t) (∫ t in T..(2 * T), M t), he, hmm, hcmp]

/-- Cauchy's theorem moves the signed integral to Re s=5/4. The horizontal
sides cost O(T^(1/8)), so the O(T^(5/8)) signed bound holds on the
critical line itself. -/
theorem norm_integral_hardyCompletedZeta_critical :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
      ‖∫ t : ℝ in T..(2 * T), hardyCompletedZeta (1 / 2 + (t : ℂ) * I)‖ ≤ C * T ^ (5 / 8 : ℝ) := by
  obtain ⟨B, hB, hb⟩ := norm_integral_hardyCompletedZeta_right
  obtain ⟨D, hD, hd⟩ := norm_hardyCompletedZeta_strip
  refine ⟨B + 2 * D * (2 : ℝ) ^ (1 / 8 : ℝ), by positivity, fun {T} hT => ?_⟩
  have hT₀ : 0 < T := by linarith
  have hab : T ≤ 2 * T := by linarith
  have H := norm_vertical_integral_sub_le_horizontal (f := hardyCompletedZeta)
    (a := 1 / 2) (b := 5 / 4) (by norm_num) hab (by
      intro z hz
      apply (differentiableAt_hardyCompletedZeta ?_ ?_).differentiableWithinAt
      all_goals rintro rfl; have h := hz.2.1; norm_num at h; linarith)
    (M := D * (2 * T) ^ (1 / 8 : ℝ)) (by
      intro x hx y hy
      have hy' : y ∈ Icc T (2 * T) := by
        rcases hy with rfl | h
        · exact ⟨le_rfl, hab⟩
        · obtain rfl := Set.mem_singleton_iff.mp h
          exact ⟨hab, le_rfl⟩
      exact (hd ⟨by linarith [hx.1], hx.2⟩ (by linarith [hy'.1])).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hy'.1]) hy'.2 (by norm_num)) hD.le))
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Real.mul_rpow
    (by norm_num : (0 : ℝ) ≤ 2) hT₀.le] at H
  have hp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T) (by norm_num : (1 / 8 : ℝ) ≤ 5 / 8)
  have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * D * (2 : ℝ) ^ (1 / 8 : ℝ) by positivity)
  linarith only [norm_sub_norm_le (∫ t in T..(2 * T), hardyCompletedZeta (1 / 2 + (t : ℂ) * I))
    (∫ t in T..(2 * T), hardyCompletedZeta (5 / 4 + (t : ℂ) * I)), H, hb hT, hm,
    mul_nonneg (show 0 ≤ D * (2 : ℝ) ^ (1 / 8 : ℝ) by positivity) (Real.rpow_nonneg hT₀.le (1 / 8 : ℝ))]

end AnalyticNumberTheory.RiemannZeta
