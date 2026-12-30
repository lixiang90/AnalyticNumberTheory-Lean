import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A rational approximation to log 2 for Euler–Maclaurin estimates -/

namespace AnalyticNumberTheory.AnalyticTools.Summation

set_option maxHeartbeats 800000 in
/-- Summing the first 70 terms of the logarithm series at 1/2 gives
a rational approximation with error at most 10⁻²⁰. -/
theorem abs_log_two_sub_decimal_le :
    |Real.log 2 - 0.69314718055994530942| ≤ 1/10^20 := by
  have h := Real.abs_log_sub_add_sum_range_le (show |(2⁻¹:ℝ)| < 1 by norm_num) 70
  have he : 1 - (2⁻¹:ℝ) = 2⁻¹ := by norm_num
  rw [he,Real.log_inv,← sub_eq_add_neg,abs_sub_comm] at h
  refine (abs_sub_le _ _ _).trans ((add_le_add h (le_refl _)).trans ?_)
  norm_num

end AnalyticNumberTheory.AnalyticTools.Summation
