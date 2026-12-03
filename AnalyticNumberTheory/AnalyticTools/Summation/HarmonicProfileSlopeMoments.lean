import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicProfileDifference

/-! # Local Mellin moments of the linear-to-quadratic correction -/

noncomputable section
open Real Set MeasureTheory
namespace AnalyticNumberTheory.AnalyticTools.Summation

private theorem slope_log_majorant {t : ℝ} (ht : 0 < t) :
    (1+|log t|)*|harmonicProfileDifferenceSlope t| ≤ 30*t^(-(1/2) : ℝ) := by
  rcases lt_or_ge t 1 with h | h
  · have hl := Real.log_le_rpow_div (inv_nonneg.mpr ht.le) (by norm_num : (0 : ℝ) < 1/4)
    rw [log_inv, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at hl
    have hp : 1 ≤ t^(-(1/4) : ℝ) := by
      rw [Real.rpow_neg ht.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos ht _)).2 (Real.rpow_le_one ht.le h.le (by norm_num))
    have hn := log_nonpos ht.le h.le
    have h₁ : 1+|log t| ≤ 5*t^(-(1/4) : ℝ) := by rw [abs_of_nonpos hn]; linarith
    have h₂ : |harmonicProfileDifferenceSlope t| ≤ 6*t^(-(1/4) : ℝ) := by
      rw [harmonicProfileDifferenceSlope_of_lt_one ht h, abs_le]
      constructor <;> linarith [one_half_lt_eulerMascheroniConstant, eulerMascheroniConstant_lt_two_thirds]
    apply (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq
    rw [show (-(1/2) : ℝ) = -(1/4) + -(1/4) by norm_num, Real.rpow_add ht]
    ring
  · have hp := Real.one_le_rpow h (by norm_num : (0 : ℝ) ≤ 1/2)
    have hl := Real.log_le_rpow_div ht.le (by norm_num : (0 : ℝ) < 1/2)
    have h₁ : 1+|log t| ≤ 3*t^(1/2 : ℝ) := by rw [abs_of_nonneg (log_nonneg h)]; linarith
    have h₂ := mul_le_mul h₁ (abs_harmonicProfileDifferenceSlope_le h) (abs_nonneg _) (by positivity)
    have he : 3*t^(1/2 : ℝ)*(4/t) = 12*t^(-(1/2) : ℝ) := by
      rw [show (-(1/2) : ℝ) = 1/2-1 by norm_num, Real.rpow_sub ht, Real.rpow_one]
      ring
    exact h₂.trans (he.le.trans (by linarith only [Real.rpow_nonneg ht.le (-(1/2) : ℝ)]))

/-- The correction slope and its absolute logarithmic moment are integrable
all the way down to zero on each finite positive interval. -/
theorem harmonicProfileDifferenceSlope_integrable {Y : ℝ} (hY : 0 < Y) :
    IntegrableOn harmonicProfileDifferenceSlope (Ioc 0 Y) ∧
    IntegrableOn (fun t : ℝ => |log t| * |harmonicProfileDifferenceSlope t|) (Ioc 0 Y) := by
  have hI := ((intervalIntegral.integrableOn_Ioo_rpow_iff hY).2
    (by norm_num : (-1 : ℝ) < -(1/2))).const_mul 30
  have hD := measurable_harmonicProfileDifferenceSlope
  have hL : Measurable (fun t : ℝ => |log t| * |harmonicProfileDifferenceSlope t|) := by fun_prop
  rw [integrableOn_Ioc_iff_integrableOn_Ioo, integrableOn_Ioc_iff_integrableOn_Ioo]
  refine ⟨hI.mono' hD.aestronglyMeasurable ?_,
    hI.mono' hL.aestronglyMeasurable ?_⟩
  all_goals
    apply (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ ?_)
    intro t ht
    have hh := slope_log_majorant ht.1
    simp only [Real.norm_eq_abs, abs_mul, abs_abs]
    nlinarith only [hh, abs_nonneg (harmonicProfileDifferenceSlope t),
      mul_nonneg (abs_nonneg (log t)) (abs_nonneg (harmonicProfileDifferenceSlope t))]

/-- The absolute δ-moment of the slope truncated at Y is at most 4Yᵟ/δ
for every positive δ and Y. -/
theorem harmonicProfileDifferenceSlope_power_moment {δ Y : ℝ} (hδ : 0 < δ) (hY : 0 < Y) :
    IntegrableOn (fun t : ℝ => t^δ*|harmonicProfileDifferenceSlope t|) (Ioc 0 Y) ∧
    (∫ t in Ioc 0 Y, t^δ*|harmonicProfileDifferenceSlope t|) ≤ 4*Y^δ/δ := by
  let M (t : ℝ) := t^δ*|harmonicProfileDifferenceSlope t|
  have hM (t : ℝ) (ht : 0 < t) : M t ≤ 4*t^(δ-1) := by
    apply (mul_le_mul_of_nonneg_left (abs_harmonicProfileDifferenceSlope_le_inv ht) (Real.rpow_nonneg ht.le δ)).trans_eq
    rw [Real.rpow_sub ht, Real.rpow_one]
    ring
  have hI : IntegrableOn (fun t : ℝ => 4*t^(δ-1)) (Ioc 0 Y) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff hY).2 (by linarith : -1 < δ-1)).const_mul 4
  have hi : IntegrableOn M (Ioc 0 Y) := by
    have hD := measurable_harmonicProfileDifferenceSlope
    have hm : Measurable M := by dsimp only [M]; fun_prop
    apply hI.mono' hm.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ ?_)
    intro t ht
    change ‖t^δ * |harmonicProfileDifferenceSlope t|‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le δ) (abs_nonneg _))]
    exact hM t ht.1
  refine ⟨hi,(setIntegral_mono_on hi hI measurableSet_Ioc (fun t ht => hM t ht.1)).trans_eq ?_⟩
  rw [← intervalIntegral.integral_of_le hY.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < δ-1)), sub_add_cancel, Real.zero_rpow hδ.ne', sub_zero]
  ring

end AnalyticNumberTheory.AnalyticTools.Summation
