import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticHarmonicProfile
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Mass and Mellin moments of the quadratic harmonic profile -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The absolute zeroth, logarithmic, and quarter-power moments of the
differentiated quadratic kernel all converge on the positive half-line. -/
theorem quadraticHarmonicProfile_integrable_moments :
    IntegrableOn (deriv quadraticHarmonicProfile) (Ioi 0) ∧
    IntegrableOn (fun y : ℝ => |log y| * |deriv quadraticHarmonicProfile y|) (Ioi 0) ∧
    IntegrableOn (fun y : ℝ => y^(1/4 : ℝ) * |deriv quadraticHarmonicProfile y|) (Ioi 0) := by
  let D := deriv quadraticHarmonicProfile
  let G (y : ℝ) := (1 + |log y| + y^(1/4 : ℝ)) * |D y|
  have hD : Measurable D := measurable_deriv _
  have hG : Measurable G := by dsimp only [G]; fun_prop
  have hG₀ {y : ℝ} (hy : 0 < y) : 0 ≤ G y := by dsimp only [G]; positivity
  have hsmall : IntegrableOn G (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hbase := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).2
      (by norm_num : (-1 : ℝ) < -(1/2))
    apply (hbase.const_mul 30).mono' hG.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ ?_)
    intro y hy
    obtain ⟨hy,hy'⟩ := hy
    have hz := Real.rpow_pos_of_pos hy (1/4 : ℝ)
    have hz₁ : y^(1/4 : ℝ) ≤ 1 := Real.rpow_le_one hy.le hy'.le (by norm_num)
    have hz₂ : 1 ≤ y^(-(1/4) : ℝ) := by rw [Real.rpow_neg hy.le]; exact (one_le_inv₀ hz).2 hz₁
    have hl := Real.log_le_rpow_div (inv_nonneg.mpr hy.le) (by norm_num : (0 : ℝ) < 1/4)
    rw [Real.log_inv, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le] at hl
    have hlog := Real.log_nonpos hy.le hy'.le
    have h₁ : 1 + |log y| + y^(1/4 : ℝ) ≤ 6*y^(-(1/4) : ℝ) := by
      rw [abs_of_nonpos hlog]; linarith
    have h₂ : |D y| ≤ 5*y^(-(1/4) : ℝ) := by
      rw [show D y = _ from deriv_quadraticHarmonicProfile_of_lt_one hy hy', abs_le]
      constructor <;> linarith [one_half_lt_eulerMascheroniConstant, eulerMascheroniConstant_lt_two_thirds]
    rw [Real.norm_eq_abs, abs_of_nonneg (hG₀ hy)]
    apply (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq
    rw [show (-(1/2) : ℝ) = -(1/4) + -(1/4) by norm_num, Real.rpow_add hy]
    ring
  have hlarge : IntegrableOn G (Ioi 1) := by
    apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(7/4) : ℝ) < -1) zero_lt_one).const_mul 12).mono' hG.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ ?_)
    intro y hy
    have hy₁ : 1 < y := hy
    have hp := zero_lt_one.trans hy₁
    have hz := Real.one_le_rpow hy₁.le (by norm_num : (0 : ℝ) ≤ 1/4)
    have hl := Real.log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 1/4)
    have h₁ : 1 + |log y| + y^(1/4 : ℝ) ≤ 6*y^(1/4 : ℝ) := by
      rw [abs_of_nonneg (Real.log_nonneg hy₁.le)]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (hG₀ hp)]
    apply (mul_le_mul h₁ (abs_deriv_quadraticHarmonicProfile_le hp) (abs_nonneg _) (by positivity)).trans_eq
    rw [show (-(7/4) : ℝ) = 1/4-2 by norm_num, Real.rpow_sub hp, Real.rpow_two]
    ring
  have H : IntegrableOn G (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
    exact hsmall.union hlarge
  refine ⟨H.mono' hD.aestronglyMeasurable ?_,
    H.mono' ((by fun_prop : Measurable (fun t : ℝ => |log t| * |D t|))).aestronglyMeasurable ?_,
    H.mono' ((by fun_prop : Measurable (fun t : ℝ => t^(1/4 : ℝ) * |D t|))).aestronglyMeasurable ?_⟩
  all_goals
    apply (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ ?_)
    intro y hy
    have hp : 0 ≤ y^(1/4 : ℝ) := Real.rpow_nonneg (le_of_lt hy) _
    simp only [G, D, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hp]
    nlinarith only [abs_nonneg (deriv quadraticHarmonicProfile y), mul_nonneg hp (abs_nonneg (deriv quadraticHarmonicProfile y)),
      mul_nonneg (abs_nonneg (log y)) (abs_nonneg (deriv quadraticHarmonicProfile y))]

/-- Integrating the differentiated kernel from zero recovers the profile at every positive cutoff. -/
theorem integral_deriv_quadraticHarmonicProfile {y : ℝ} (hy : 0 < y) :
    (∫ t in Ioc 0 y, deriv quadraticHarmonicProfile t) = quadraticHarmonicProfile y := by
  rw [← intervalIntegral.integral_of_le hy.le]
  have hi : IntegrableOn (deriv quadraticHarmonicProfile) (Ioc 0 y) :=
    quadraticHarmonicProfile_integrable_moments.1.mono_set Ioc_subset_Ioi_self
  have hd {t : ℝ} (ht : 0 < t) := (hasDerivAt_quadraticHarmonicProfile ht).differentiableAt.hasDerivAt
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hy (fun t ht => hd ht.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).2 hi)
    (tendsto_quadraticHarmonicProfile_zero.mono_left nhdsWithin_le_nhds)
    ((hd hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [sub_zero] using H

/-- The signed mass of the differentiated kernel is one. -/
theorem integral_quadraticHarmonicProfile_mass : (∫ t in Ioi 0, deriv quadraticHarmonicProfile t) = 1 := by
  have H := intervalIntegral_tendsto_integral_Ioi 0 quadraticHarmonicProfile_integrable_moments.1 tendsto_id
  apply tendsto_nhds_unique H
  apply tendsto_quadraticHarmonicProfile_atTop.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change quadraticHarmonicProfile t = ∫ y in 0..t, deriv quadraticHarmonicProfile y
  rw [intervalIntegral.integral_of_le ht.le, integral_deriv_quadraticHarmonicProfile ht]

end AnalyticNumberTheory.AnalyticTools.Summation
