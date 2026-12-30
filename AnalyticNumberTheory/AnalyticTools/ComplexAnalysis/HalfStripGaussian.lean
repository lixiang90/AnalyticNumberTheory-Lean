import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.PhragmenLindelof

/-! # A Gaussian with an affine exponent for conductor-height interpolation -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- On heights at least one, the log distance after a common positive rescaling
is at most the original distance. -/
theorem abs_log_scaled_height_sub_le {Q t u : ℝ} (hQ : 0 < Q) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    |Real.log (Q*t) - Real.log (Q*u)| ≤ |t-u| := by
  have aux {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
      Real.log x - Real.log y ≤ |x-y| := by
    have hy' := zero_lt_one.trans_le hy
    rw [← Real.log_div (zero_lt_one.trans_le hx).ne' hy'.ne']
    calc
      _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos (zero_lt_one.trans_le hx) hy')
      _ = (x-y) / y := by rw [sub_div, div_self hy'.ne']
      _ ≤ |x-y| / y := div_le_div_of_nonneg_right (le_abs_self _) hy'.le
      _ ≤ |x-y| := div_le_self (abs_nonneg _) hy
  rw [Real.log_mul hQ.ne' (zero_lt_one.trans_le ht).ne',
    Real.log_mul hQ.ne' (zero_lt_one.trans_le hu).ne', add_sub_add_left_eq_sub]
  exact abs_sub_le_iff.mpr ⟨aux ht hu,by rw [abs_sub_comm]; exact aux hu ht⟩

/-- At a chosen point s the weight cancels the interpolated power of Q times its height.
The Gaussian localizes boundary estimates to heights near that point. -/
def halfStripGaussian (a b α β Q : ℝ) (s z : ℂ) : ℂ :=
  exp ((z-s)^2 - (((α:ℂ) * (b-z) + (β:ℂ) * (z-a)) / ((b-a:ℝ):ℂ)) *
    (Real.log (Q*s.im):ℂ))

/-- The weight is entire in the variable of the maximum principle. -/
theorem differentiable_halfStripGaussian (a b α β Q : ℝ) (s : ℂ) :
    Differentiable ℂ (halfStripGaussian a b α β Q s) := by
  unfold halfStripGaussian
  fun_prop

/-- The logarithm of the modulus is quadratic in the height difference. -/
theorem norm_halfStripGaussian (a b α β Q : ℝ) (s z : ℂ) :
    ‖halfStripGaussian a b α β Q s z‖ = Real.exp ((z.re-s.re)^2 - (z.im-s.im)^2 -
      linearInterp a b α β z.re * Real.log (Q*s.im)) := by
  rw [halfStripGaussian, norm_exp]
  congr 1
  simp only [pow_two, sub_re, mul_re, ofReal_re, ofReal_im, sub_im, div_ofReal_re,
    add_re, linearInterp, mul_zero]
  ring

variable {a b α β Q : ℝ} {s z : ℂ}

/-- At the center the Gaussian is exactly the reciprocal of the desired power. -/
theorem norm_halfStripGaussian_self (a b α β : ℝ) (hQ : 0 < Q) (hs : 0 < s.im) :
    ‖halfStripGaussian a b α β Q s s‖ =
      ((Q*s.im) ^ linearInterp a b α β s.re)⁻¹ := by
  rw [norm_halfStripGaussian, Real.rpow_def_of_pos (mul_pos hQ hs), ← Real.exp_neg]
  congr 1
  ring

private theorem re_diff_sq_le (hs : s.re ∈ Icc a b) (hz : z.re ∈ Icc a b) :
    (z.re-s.re)^2 ≤ (b-a)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr (show z.re-s.re ≤ b-a by
    linarith [hs.1,hz.2])) (show 0 ≤ b-a+(z.re-s.re) by linarith [hs.2,hz.1])]

/-- A bound independent of the running variable for the auxiliary growth hypothesis.
The center and scale are fixed before the maximum principle is applied. -/
theorem norm_halfStripGaussian_le (α β Q : ℝ) (hab : a < b)
    (hs : s.re ∈ Icc a b) (hz : z.re ∈ Icc a b) :
    ‖halfStripGaussian a b α β Q s z‖ ≤
      Real.exp ((b-a)^2 + max |α| |β| * |Real.log (Q*s.im)|) := by
  rw [norm_halfStripGaussian, Real.exp_le_exp, sub_eq_add_neg (_ - _)]
  refine add_le_add ((sub_le_self _ (sq_nonneg _)).trans (re_diff_sq_le hs hz)) ?_
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_linearInterp_le hz.1 hz.2 hab) (abs_nonneg _)

/-- The Gaussian absorbs the change of height in the boundary power. Completing the
square produces a constant independent of the scale, the point and the bottom height. -/
theorem norm_halfStripGaussian_mul_rpow_le (α β : ℝ) (hab : a < b) (hQ : 0 < Q)
    (hs : s.re ∈ Icc a b) (hst : 1 ≤ s.im) (hz : z.re ∈ Icc a b) (hzt : 1 ≤ z.im) :
    ‖halfStripGaussian a b α β Q s z‖ * (Q*z.im) ^ linearInterp a b α β z.re ≤
      Real.exp ((b-a)^2 + (max |α| |β|)^2 / 4) := by
  let K := max |α| |β|
  have hK : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
  have h : linearInterp a b α β z.re * (Real.log (Q*z.im) - Real.log (Q*s.im)) ≤
      K * |z.im-s.im| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_linearInterp_le hz.1 hz.2 hab)
      (abs_log_scaled_height_sub_le hQ hzt hst) (abs_nonneg _) hK
  rw [norm_halfStripGaussian, Real.rpow_def_of_pos (mul_pos hQ (zero_lt_one.trans_le hzt)),
    ← Real.exp_add, Real.exp_le_exp]
  have hsq := sq_nonneg (|z.im-s.im| - K/2)
  change _ ≤ (b-a)^2 + K^2 / 4
  nlinarith only [re_diff_sq_le hs hz, h, hsq, sq_abs (z.im-s.im)]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
