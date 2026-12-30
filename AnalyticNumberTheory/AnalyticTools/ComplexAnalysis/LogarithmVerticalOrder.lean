import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.SignedVerticalOrder

/-! # A vertical order whose infimum is not attained -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The principal logarithm is not bounded on the ends of any vertical line. -/
theorem not_hasHeightPower_log_zero (x : ℝ) : ¬ HasHeightPower log x 0 := by
  rintro ⟨C,T,_,hT,h⟩
  let t := max T (Real.exp (C+1))
  let z := (x:ℂ)+t*I
  have ht : T ≤ |t| := (le_max_left _ _).trans (le_abs_self _)
  have h₁ : |t| ≤ ‖z‖ := by simpa [z] using abs_im_le_norm z
  have h₂ : Real.exp (C+1) ≤ ‖z‖ :=
    (le_max_right _ _).trans ((le_abs_self t).trans h₁)
  have h₃ : C+1 ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le
    (zero_lt_one.trans_le (hT.trans (ht.trans h₁)))).mpr h₂
  have h₄ : ‖log z‖ ≤ C := by simpa only [Real.rpow_zero, mul_one] using h t ht
  have h₅ := (re_le_norm (log z)).trans h₄
  rw [log_re] at h₅
  linarith

/-- The principal logarithm admits precisely the strictly positive exponents,
on every fixed vertical line. -/
theorem hasHeightPower_log_iff (x μ : ℝ) : HasHeightPower log x μ ↔ 0 < μ := by
  constructor
  · exact fun h => lt_of_not_ge (fun he => not_hasHeightPower_log_zero x (h.mono he))
  intro hμ
  refine ⟨(2:ℝ)^μ/μ + Real.pi,max 1 |x|,by positivity,le_max_left _ _,fun t ht => ?_⟩
  let z := (x:ℂ)+t*I
  have ht1 := (le_max_left _ _).trans ht
  have hlo : |t| ≤ ‖z‖ := by simpa [z] using abs_im_le_norm z
  have hhi : ‖z‖ ≤ 2 * |t| := by
    have hz : ‖z‖ ≤ |x|+|t| := by simpa [z] using norm_le_abs_re_add_abs_im z
    linarith only [hz,(le_max_right _ _).trans ht]
  calc
    ‖log z‖ ≤ |(log z).re| + |(log z).im| := norm_le_abs_re_add_abs_im _
    _ ≤ (2*|t|)^μ/μ + Real.pi := by
      rw [log_re,log_im,abs_of_nonneg (Real.log_nonneg (ht1.trans hlo))]
      exact add_le_add ((Real.log_le_rpow_div (norm_nonneg z) hμ).trans
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hhi hμ.le) hμ.le))
          (abs_arg_le_pi _)
    _ ≤ ((2:ℝ)^μ/μ + Real.pi) * |t|^μ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg t), add_mul, div_mul_eq_mul_div]
      exact add_le_add le_rfl (le_mul_of_one_le_right Real.pi_pos.le
        (Real.one_le_rpow ht1 hμ.le))

/-- Order zero does not imply boundedness. On the logarithm the exponent zero
is the infimum of the admissible exponents but does not belong to their set. -/
theorem signedVerticalOrder_log (x : ℝ) : signedVerticalOrder log x = 0 := by
  rw [← EReal.coe_zero]
  refine le_antisymm (signedVerticalOrder_le_iff.mpr (fun ε hε => ?_))
    (le_of_not_gt (fun h => not_hasHeightPower_log_zero x (hasHeightPower_of_order_lt h)))
  rw [zero_add]
  exact (hasHeightPower_log_iff x ε).mpr hε

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
