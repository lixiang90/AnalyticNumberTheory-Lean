import AnalyticNumberTheory.AnalyticTools.Gamma.StirlingComparison
import AnalyticNumberTheory.AnalyticTools.Gamma.LogarithmStirling

/-! # First-omitted-term bounds for log Gamma and digamma -/

noncomputable section
open Complex Finset
open scoped Nat
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- Exact logarithmic error after retaining m odd inverse powers. -/
theorem logGamma_sub_approx_eq_difference (m : ℕ) {s : ℂ} (hs : s ∈ slitPlane) :
    logGamma s - logGammaApprox m s =
      ((2*m+1)! : ℂ) * stirlingDifference (2*(m+1)) (2*m+1) s := by
  rw [logGamma_stirling_expansion (2*m) hs, logGammaApprox_eq, sum_range_succ,
    stirlingDifference_eq _ (Nat.succ_pos _) hs, Nat.mul_succ,
    stirlingCoefficient, Nat.factorial_succ (2*m)]
  have h : ((2*m+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ofReal_mul, ofReal_natCast, Nat.cast_mul]
  field_simp [slitPlane_ne_zero hs, h]
  ring

/-- Truncation of the digamma expansion after m even inverse powers beyond the linear term. -/
def digammaApprox (m : ℕ) (s : ℂ) : ℂ :=
  log s - 1/(2*s) - ∑ n ∈ range (2*m), (n+1:ℂ)*(stirlingCoefficient n : ℂ)/s^(n+2)

/-- Exact digamma error with the kernel value subtracted inside the integral. -/
theorem digamma_sub_approx_eq_difference (m : ℕ) {s : ℂ} (hs : s ∈ slitPlane) :
    digamma s - digammaApprox m s =
      -((2*m+2)! : ℂ) * stirlingDifference (2*(m+1)) (2*m+2) s := by
  rw [digamma_stirling_expansion (2*m) hs, digammaApprox, sum_range_succ,
    stirlingDifference_eq _ (Nat.succ_pos _) hs, Nat.mul_succ,
    stirlingCoefficient, Nat.factorial_succ (2*m+1), Nat.factorial_succ (2*m)]
  have h : ((2*m+2:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [ofReal_mul, ofReal_natCast, Nat.cast_mul]
  field_simp [slitPlane_ne_zero hs, h]
  push_cast
  ring

/-- The first omitted coefficient bounds the logarithmic error strictly,
with angular factor sec(arg(s)/2)^(2m+2). -/
theorem norm_logGamma_sub_approx_lt (m : ℕ) {s : ℂ} (hs : s ∈ slitPlane) :
    ‖logGamma s - logGammaApprox m s‖ <
      |stirlingCoefficient (2*m)| / ‖s‖^(2*m+1) / Real.cos (s.arg/2)^(2*m+2) := by
  have he := norm_stirlingDifference_lt (Nat.succ_pos m) (Nat.succ_pos (2*m)) hs
  rw [logGamma_sub_approx_eq_difference m hs, norm_mul, norm_natCast]
  refine (mul_lt_mul_of_pos_left he (show 0 < ((2*m+1)! : ℝ) by positivity)).trans_eq ?_
  rw [stirlingCoefficient, abs_mul, abs_of_nonneg (show 0 ≤ ((2*m)! : ℝ) from Nat.cast_nonneg _), Nat.factorial_succ (2*m),
    Nat.cast_mul, Nat.mul_succ]
  have hn : (0:ℝ) < ((2*m+1:ℕ):ℝ) := by positivity
  have hc := cos_half_arg_pos_of_mem_slitPlane hs
  have hr := norm_pos_iff.mpr (slitPlane_ne_zero hs)
  field_simp

/-- The digamma analogue has the next even power of the radius and one
additional factor of sec(arg(s)/2). -/
theorem norm_digamma_sub_approx_lt (m : ℕ) {s : ℂ} (hs : s ∈ slitPlane) :
    ‖digamma s - digammaApprox m s‖ <
      (2*m+1:ℕ) * |stirlingCoefficient (2*m)| / ‖s‖^(2*m+2) / Real.cos (s.arg/2)^(2*m+3) := by
  have he := norm_stirlingDifference_lt (Nat.succ_pos m) (Nat.succ_pos (2*m+1)) hs
  rw [digamma_sub_approx_eq_difference m hs, norm_mul, norm_neg, norm_natCast]
  refine (mul_lt_mul_of_pos_left he (show 0 < ((2*m+2)! : ℝ) by positivity)).trans_eq ?_
  rw [stirlingCoefficient, abs_mul, abs_of_nonneg (show 0 ≤ ((2*m)! : ℝ) from Nat.cast_nonneg _),
    Nat.factorial_succ (2*m+1), Nat.factorial_succ (2*m), Nat.mul_succ]
  simp only [Nat.cast_mul]
  have hn : (0:ℝ) < ((2*m+2:ℕ):ℝ) := by positivity
  have hc := cos_half_arg_pos_of_mem_slitPlane hs
  have hr := norm_pos_iff.mpr (slitPlane_ne_zero hs)
  field_simp

end AnalyticNumberTheory.AnalyticTools.Gamma
