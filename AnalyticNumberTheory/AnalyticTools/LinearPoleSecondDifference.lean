import AnalyticNumberTheory.AnalyticTools.LinearPoleSlope

/-! # Additive second differences of the linear pole weights -/

noncomputable section

open Complex Real Set MeasureTheory Filter
namespace AnalyticNumberTheory.AnalyticTools

/-- The forward second difference at unit spacing of one integrated pole term. -/
def linearPoleSecondDifference (ω : ℂ) (x : ℝ) : ℂ :=
  linearPoleWeight ω (x + 2) - 2 * linearPoleWeight ω (x + 1) + linearPoleWeight ω x

/-- Second differences commute with an absolutely convergent family of
pole weights at each of the three endpoints. -/
theorem hasSum_linearPoleSecondDifference {ι : Type*} {a : ι → ℂ} {x : ℝ}
    (h₀ : Summable fun n => linearPoleWeight (a n) x)
    (h₁ : Summable fun n => linearPoleWeight (a n) (x + 1))
    (h₂ : Summable fun n => linearPoleWeight (a n) (x + 2)) :
    HasSum (fun n => linearPoleSecondDifference (a n) x)
      ((∑' n, linearPoleWeight (a n) (x + 2)) - 2 * (∑' n, linearPoleWeight (a n) (x + 1)) +
        (∑' n, linearPoleWeight (a n) x)) :=
  (h₂.hasSum.sub (h₁.hasSum.mul_left 2)).add h₀.hasSum

/-- Twice applying the fundamental theorem of calculus expresses the
second difference as an integral over a unit parallelogram. -/
theorem linearPoleSecondDifference_eq_double_integral {ω : ℂ} (hω : ω ≠ 0) (hω' : ω ≠ -1)
    {x : ℝ} (hx : 0 < x) :
    linearPoleSecondDifference ω x =
      ∫ u : ℝ in x..(x + 1), ∫ v : ℝ in u..(u + 1), (v : ℂ) ^ (ω - 1) := by
  let A (u : ℝ) := (u : ℂ) ^ ω / ω
  have hd {v : ℝ} (hv : 0 < v) : HasDerivAt A ((v : ℂ) ^ (ω - 1)) v := by
    apply ((hasDerivAt_ofReal_cpow_const hv.ne' hω).div_const ω).congr_deriv
    field_simp
  have hc {u : ℝ} (hu : 0 < u) : IntervalIntegrable (fun v : ℝ => (v : ℂ) ^ (ω - 1)) volume u (u + 1) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
    intro v hv
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (hu.trans_le hv.1).ne')).continuousWithinAt
  have inner {u : ℝ} (hu : 0 < u) :
      (∫ v : ℝ in u..(u + 1), (v : ℂ) ^ (ω - 1)) = A (u + 1) - A u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v hv => hd (hu.trans_le ((uIcc_of_le (by linarith : u ≤ u + 1) ▸ hv).1))) (hc hu)
  have outer {u : ℝ} (hu : 0 < u) :
      HasDerivAt (fun v : ℝ => linearPoleWeight ω (v + 1) - linearPoleWeight ω v) (A (u + 1) - A u) u := by
    have h₁ := (hasDerivAt_linearPoleWeight hω hω' (by linarith : 0 < u + 1)).comp_add_const u 1
    exact h₁.sub (hasDerivAt_linearPoleWeight hω hω' hu)
  have hA : IntervalIntegrable (fun v => A (v + 1) - A v) volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
    intro v hv
    have hp := hx.trans_le hv.1
    exact (((hd (by linarith : 0 < v + 1)).continuousAt.comp (f := fun y : ℝ => y + 1) (by fun_prop)).sub
      (hd hp).continuousAt).continuousWithinAt
  rw [intervalIntegral.integral_congr (g := fun u => A (u + 1) - A u)
    (fun u hu => inner (hx.trans_le ((uIcc_of_le (by linarith : x ≤ x + 1) ▸ hu).1))),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => outer (hx.trans_le ((uIcc_of_le (by linarith : x ≤ x + 1) ▸ hu).1))) hA]
  dsimp only [linearPoleSecondDifference]
  rw [show x + 1 + 1 = x + 2 by ring]
  ring

/-- The second-difference contribution of a pole with real part at most
one is bounded by x^(Re ω−1), independently of its imaginary part. -/
theorem norm_linearPoleSecondDifference_le {ω : ℂ} (hω : ω ≠ 0) (hω' : ω ≠ -1)
    (hσ : ω.re ≤ 1) {x : ℝ} (hx : 0 < x) :
    ‖linearPoleSecondDifference ω x‖ ≤ x ^ (ω.re - 1) := by
  rw [linearPoleSecondDifference_eq_double_integral hω hω' hx]
  have pointwise {u : ℝ} (hu : x ≤ u) :
      ‖∫ v : ℝ in u..(u + 1), (v : ℂ) ^ (ω - 1)‖ ≤ x ^ (ω.re - 1) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u + 1)
      (C := x ^ (ω.re - 1)) (f := fun v : ℝ => (v : ℂ) ^ (ω - 1)) (fun v hv => by
        rw [uIoc_of_le (by linarith : u ≤ u + 1)] at hv
        have hxv := hu.trans hv.1.le
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hx.trans_le hxv), Complex.sub_re, Complex.one_re]
        exact Real.rpow_le_rpow_of_nonpos hx hxv (by linarith))
    simpa using h
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + 1)
    (f := fun u : ℝ => ∫ v : ℝ in u..(u + 1), (v : ℂ) ^ (ω - 1)) (C := x ^ (ω.re - 1))
    (fun u hu => pointwise (u := u) ((uIoc_of_le (by linarith : x ≤ x + 1) ▸ hu).1.le))
  simpa using h

/-- Each fixed pole in the open half-plane Re ω < 1 contributes a
second difference tending to zero at positive infinity. -/
theorem tendsto_linearPoleSecondDifference_atTop {ω : ℂ} (hω : ω ≠ 0) (hω' : ω ≠ -1) (hσ : ω.re < 1) :
    Tendsto (linearPoleSecondDifference ω) atTop (nhds 0) := by
  apply squeeze_zero_norm' _ (tendsto_rpow_neg_atTop (sub_pos.mpr hσ))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simpa [neg_sub] using norm_linearPoleSecondDifference_le hω hω' hσ.le hx

end AnalyticNumberTheory.AnalyticTools
