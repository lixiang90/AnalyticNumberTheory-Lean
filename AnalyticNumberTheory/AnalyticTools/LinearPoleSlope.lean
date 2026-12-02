import AnalyticNumberTheory.AnalyticTools.LinearPoleMean
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Linear differences of pole contributions

The real derivative of x^ω/ω is x^(ω−1). On the critical line its norm is
1/√x at every ordinate, giving an ordinate-independent error for linear averaging.
-/

noncomputable section

open Complex Set MeasureTheory

namespace AnalyticNumberTheory.AnalyticTools

/-- The signed linear difference quotient of one integrated pole. -/
def linearPoleSlope (ω : ℂ) (x h : ℝ) : ℂ :=
  (linearPoleWeight ω (x+h)-linearPoleWeight ω x)/(h : ℂ)

/-- Signed differences commute with an absolutely convergent pole expansion at both endpoints. -/
theorem hasSum_linearPoleSlope {ι : Type*} {a : ι → ℂ} {x h : ℝ}
    (h₀ : Summable fun n => linearPoleWeight (a n) x)
    (h₁ : Summable fun n => linearPoleWeight (a n) (x+h)) :
    HasSum (fun n => linearPoleSlope (a n) x h)
      (((∑' n, linearPoleWeight (a n) (x+h))-(∑' n, linearPoleWeight (a n) x))/(h : ℂ)) :=
  (h₁.hasSum.sub h₀.hasSum).div_const _

/-- Subtracting endpoints eliminates the normalization constant in the numerator. -/
theorem linearPoleSlope_eq_cpow (ω : ℂ) (x h : ℝ) :
    linearPoleSlope ω x h =
      (((x+h : ℝ) : ℂ)^(ω+1)-(x : ℂ)^(ω+1))/((h : ℂ)*ω*(ω+1)) := by
  unfold linearPoleSlope linearPoleWeight
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Differentiation of the integrated pole recovers the sharp residue. -/
theorem hasDerivAt_linearPoleWeight {ω : ℂ} (hω : ω ≠ 0) (hω' : ω ≠ -1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (linearPoleWeight ω) ((x : ℂ)^ω/ω) x := by
  have hw : ω+1 ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using hω'
  have d := ((hasDerivAt_ofReal_cpow_const hx.ne' hw).sub_const 1).div_const (ω*(ω+1))
  apply d.congr_deriv
  rw [add_sub_cancel_right]
  field_simp

private theorem hasDerivAt_residue {ω : ℂ} (hω : ω ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ)^ω/ω) ((x : ℂ)^(ω-1)) x := by
  apply ((hasDerivAt_ofReal_cpow_const hx.ne' hω).div_const ω).congr_deriv
  field_simp

/-- A signed pole slope is the unit-interval average of the sharp residues between
its endpoints. This formula works for both directions of the step. -/
theorem linearPoleSlope_eq_integral {ω : ℂ} (hω : ω ≠ 0) (hω' : ω ≠ -1)
    {x h : ℝ} (hx : 0 < x) (hxh : 0 < x+h) (hh : h ≠ 0) :
    linearPoleSlope ω x h = ∫ t in (0 : ℝ)..1, ((x+h*t : ℝ) : ℂ)^ω/ω := by
  let f (v : ℝ) := (v : ℂ)^ω/ω
  have hp (v : ℝ) (hv : v ∈ uIcc x (x+h)) : 0 < v := (lt_min hx hxh).trans_le hv.1
  have hi : IntervalIntegrable f volume x (x+h) :=
    (show ContinuousOn f (uIcc x (x+h)) from fun v hv =>
      (hasDerivAt_residue hω (hp v hv)).continuousAt.continuousWithinAt).intervalIntegrable
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => hasDerivAt_linearPoleWeight hω hω' (hp v hv)) hi
  change _ = ∫ t in (0 : ℝ)..1, f (x+h*t)
  rw [intervalIntegral.integral_comp_add_mul f hh x]
  simp only [mul_zero, add_zero, mul_one, Complex.real_smul, Complex.ofReal_inv]
  rw [H, linearPoleSlope]
  ring

private theorem abs_mul_param_le (h : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |h*t| ≤ |h| := by
  rw [abs_mul, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right (abs_nonneg h) ht.2

/-- If |v^(ω−1)| ≤ K throughout the step, the discrepancy from the sharp
residue at x is at most K|h|/2. -/
theorem norm_linearPoleSlope_sub_residue_le {ω : ℂ} (hω : ω ≠ 0) (hω' : ω ≠ -1)
    {x h K : ℝ} (hx : |h| < x) (hh : h ≠ 0)
    (hK : ∀ v ∈ Icc (x-|h|) (x+|h|), ‖(v : ℂ)^(ω-1)‖ ≤ K) :
    ‖linearPoleSlope ω x h-(x : ℂ)^ω/ω‖ ≤ K*|h|/2 := by
  let S := Icc (x-|h|) (x+|h|)
  let f (v : ℝ) := (v : ℂ)^ω/ω
  have hx₀ := (abs_nonneg h).trans_lt hx
  have hxh : 0 < x+h := by linarith [neg_abs_le h]
  have hmem (t : ℝ) (ht : t ∈ Icc 0 1) : x+h*t ∈ S := by
    obtain ⟨hl,hu⟩ := abs_le.mp (abs_mul_param_le h ht)
    exact ⟨by linarith, by linarith⟩
  have hbase : x ∈ S := ⟨by linarith [abs_nonneg h], by linarith [abs_nonneg h]⟩
  have hp (v : ℝ) (hv : v ∈ S) : 0 < v := (sub_pos.mpr hx).trans_le hv.1
  have hd (v : ℝ) (hv : v ∈ S) : HasDerivWithinAt f ((v : ℂ)^(ω-1)) S v :=
    (hasDerivAt_residue hω (hp v hv)).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc 0 1) : ‖f (x+h*t)-f x‖ ≤ K*(|h| *t) := by
    have H := (convex_Icc (x-|h|) (x+|h|)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hK hbase (hmem t ht)
    simpa only [add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1] using H
  have hf : ContinuousOn f S := fun v hv => (hasDerivAt_residue hω (hp v hv)).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun t : ℝ => f (x+h*t)) (Icc 0 1) :=
    hf.comp (show ContinuousOn (fun t : ℝ => x+h*t) (Icc 0 1) by fun_prop) hmem
  have hI : (∫ t in (0 : ℝ)..1, f (x+h*t)-f x) = linearPoleSlope ω x h-f x := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const,
      linearPoleSlope_eq_integral hω hω' hx₀ hxh hh, intervalIntegral.integral_const]
    simp [f]
  change ‖linearPoleSlope ω x h-f x‖ ≤ _
  rw [← hI]
  apply (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun t ht => hbound t (Ioc_subset_Icc_self ht))
    ((show Continuous (fun t : ℝ => K*(|h| *t)) by fun_prop).intervalIntegrable ..)).trans_eq
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- On the critical line the pointwise discrepancy is uniform in the ordinate.
Only the distance of the full step from the origin enters the denominator. -/
theorem norm_linearPoleSlope_sub_residue_le_critical {ω : ℂ} (hω : ω.re = 1/2)
    {x h : ℝ} (hx : |h| < x) (hh : h ≠ 0) :
    ‖linearPoleSlope ω x h-(x : ℂ)^ω/ω‖ ≤ |h|/(2*Real.sqrt (x-|h|)) := by
  have hn : ω ≠ 0 := by intro he; simp [he] at hω
  have hn' : ω ≠ -1 := by intro he; norm_num [he] at hω
  have h := norm_linearPoleSlope_sub_residue_le hn hn' hx hh (K := (Real.sqrt (x-|h|))⁻¹) (by
    intro v hv
    have hv₀ := (sub_pos.mpr hx).trans_le hv.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv₀, Complex.sub_re, Complex.one_re, hω,
      show (1:ℝ)/2-1 = -(1/2) by ring, Real.rpow_neg hv₀.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr hx)) (Real.sqrt_le_sqrt hv.1))
  exact h.trans_eq (by ring)

/-- High ordinates give inverse-square decay directly from the two endpoint powers. -/
theorem norm_linearPoleSlope_le_height {ω : ℂ} (him : ω.im ≠ 0) {x h : ℝ}
    (hx : 0 < x) (hxh : 0 < x+h) (hh : h ≠ 0) :
    ‖linearPoleSlope ω x h‖ ≤ ((x+h)^(ω.re+1)+x^(ω.re+1))/(|h| * ω.im^2) := by
  have hl₁ := Complex.abs_im_le_norm ω
  have hl₂ : |ω.im| ≤ ‖ω+1‖ := by simpa using Complex.abs_im_le_norm (ω+1)
  have hden : |h| * ω.im^2 ≤ (|h| *‖ω‖)*‖ω+1‖ := by
    rw [← sq_abs, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hl₁ hl₂ (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  rw [linearPoleSlope_eq_cpow, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (div_le_div_of_nonneg_right (norm_sub_le ..) (by positivity)).trans
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hxh, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.add_re, Complex.one_re]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos (abs_pos.mpr hh) (sq_pos_of_ne_zero him)) hden

end AnalyticNumberTheory.AnalyticTools
