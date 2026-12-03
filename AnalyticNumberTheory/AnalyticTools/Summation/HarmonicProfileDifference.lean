import AnalyticNumberTheory.AnalyticTools.Summation.LinearHarmonicProfile
import AnalyticNumberTheory.AnalyticTools.Summation.EulerMaclaurin
import AnalyticNumberTheory.AnalyticTools.HarmonicRemainder
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # The difference between the linear and quadratic harmonic profiles -/

noncomputable section
open Real Filter Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The combination of the two profiles whose leading constants cancel. -/
def harmonicProfileDifference (y : ℝ) := 2*linearHarmonicProfile y - quadraticHarmonicProfile y

/-- The difference is the logarithmic derivative in the scale variable,
y times the ordinary derivative of the quadratic profile. -/
theorem harmonicProfileDifference_eq {y : ℝ} (hy : 0 < y) :
    harmonicProfileDifference y = y*deriv quadraticHarmonicProfile y := by
  rw [harmonicProfileDifference, linearHarmonicProfile_eq_quadratic hy]
  ring

/-- The correction decays inversely in the scale variable. -/
theorem abs_harmonicProfileDifference_le {y : ℝ} (hy : 0 < y) :
    |harmonicProfileDifference y| ≤ 2/y := by
  rw [harmonicProfileDifference_eq hy, abs_mul, abs_of_pos hy]
  exact (mul_le_mul_of_nonneg_left (abs_deriv_quadraticHarmonicProfile_le hy) hy.le).trans_eq (by field_simp)

/-- Below one, the difference is y(1/2−γ−log y). -/
theorem harmonicProfileDifference_of_lt_one {y : ℝ} (hy : y < 1) :
    harmonicProfileDifference y = y*(1/2-eulerMascheroniConstant-log y) := by
  rw [harmonicProfileDifference, linearHarmonicProfile_of_lt_one hy, quadraticHarmonicProfile_of_lt_one hy]
  ring

private theorem continuousAt_difference_pos {y : ℝ} (hy : 0 < y) : ContinuousAt harmonicProfileDifference y := by
  have he : harmonicProfileDifference =ᶠ[𝓝 y] fun t : ℝ =>
      t*(quadraticHarmonicRemainder t + (1/6-periodicBernoulli 2 t)/t^2) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    rw [harmonicProfileDifference_eq ht, (hasDerivAt_quadraticHarmonicProfile ht).deriv,
      periodicBernoulli_two, Int.fract, natCast_floor_eq_intCast_floor ht.le]
    ring
  apply ContinuousAt.congr_of_eventuallyEq _ he
  exact continuousAt_id.mul ((hasDerivAt_quadraticHarmonicRemainder hy).continuousAt.add
    ((continuousAt_const.sub (continuous_periodicBernoulli (by decide : 2 ≠ 1)).continuousAt).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hy.ne')))

/-- The correction is continuous on the nonnegative half-line, including all integer cutoffs. -/
theorem continuousOn_harmonicProfileDifference : ContinuousOn harmonicProfileDifference (Ici 0) := by
  intro y hy
  change 0 ≤ y at hy
  rcases eq_or_lt_of_le hy with rfl | hp
  · apply ContinuousAt.continuousWithinAt
    have he : harmonicProfileDifference =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ =>
        t*(1/2-eulerMascheroniConstant)-t*log t := by
      filter_upwards [gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
      rw [harmonicProfileDifference_of_lt_one ht]; ring
    exact ((continuousAt_id.mul_const _).sub Real.continuous_mul_log.continuousAt).congr_of_eventuallyEq he
  · exact (continuousAt_difference_pos hp).continuousWithinAt

/-- An explicit right derivative at positive real cutoffs, with the endpoint
included in the harmonic number. -/
def harmonicProfileDifferenceSlope (y : ℝ) :=
  2*((harmonic ⌊y⌋₊ : ℝ)-log y-eulerMascheroniConstant) - deriv quadraticHarmonicProfile y

/-- At integers the one-sided derivative accounts for the change in the cutoff. -/
theorem hasDerivWithinAt_harmonicProfileDifference {y : ℝ} (hy : 0 < y) :
    HasDerivWithinAt harmonicProfileDifference (harmonicProfileDifferenceSlope y) (Ici y) y :=
  ((hasDerivWithinAt_linearHarmonicProfile_right hy).const_mul 2).sub
    (hasDerivAt_quadraticHarmonicProfile hy).differentiableAt.hasDerivAt.hasDerivWithinAt

/-- The right derivative defines a measurable integrand on the real line. -/
theorem measurable_harmonicProfileDifferenceSlope : Measurable harmonicProfileDifferenceSlope := by
  have h : Measurable (fun y : ℝ => (harmonic ⌊y⌋₊ : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (harmonic n : ℝ))).comp (by fun_prop)
  exact ((h.sub Real.measurable_log).sub_const eulerMascheroniConstant).const_mul 2 |>.sub (measurable_deriv _)

/-- For scales at least one the right derivative is bounded by 4/y. -/
theorem abs_harmonicProfileDifferenceSlope_le {y : ℝ} (hy : 1 ≤ y) :
    |harmonicProfileDifferenceSlope y| ≤ 4/y := by
  have hp := zero_lt_one.trans_le hy
  have hd : 2/y^2 ≤ 2/y := by
    apply div_le_div_of_nonneg_left (by norm_num) hp
    nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hy)]
  unfold harmonicProfileDifferenceSlope
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (AnalyticTools.harmonic_floor_remainder hp) (by norm_num))
    ((abs_deriv_quadraticHarmonicProfile_le hp).trans hd)).trans_eq (by ring)

/-- On the initial interval the slope has only a logarithmic singularity. -/
theorem harmonicProfileDifferenceSlope_of_lt_one {y : ℝ} (hy : 0 < y) (hy' : y < 1) :
    harmonicProfileDifferenceSlope y = -log y-eulerMascheroniConstant-1/2 := by
  rw [harmonicProfileDifferenceSlope, Nat.floor_eq_zero.mpr hy', harmonic_zero, Rat.cast_zero,
    deriv_quadraticHarmonicProfile_of_lt_one hy hy']
  ring

/-- The reciprocal bound on the slope also holds below the first integer. -/
theorem abs_harmonicProfileDifferenceSlope_le_inv {y : ℝ} (hy : 0 < y) :
    |harmonicProfileDifferenceSlope y| ≤ 4/y := by
  rcases le_or_gt 1 y with h | h
  · exact abs_harmonicProfileDifferenceSlope_le h
  rw [harmonicProfileDifferenceSlope_of_lt_one hy h, abs_le, div_eq_mul_inv]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [log_inv] at hl
  have hi := (one_le_inv₀ hy).2 h.le
  have hlog := Real.log_nonpos hy.le h.le
  constructor <;> linarith only [hl, hi, hlog, eulerMascheroniConstant_lt_two_thirds, one_half_lt_eulerMascheroniConstant]

end AnalyticNumberTheory.AnalyticTools.Summation
