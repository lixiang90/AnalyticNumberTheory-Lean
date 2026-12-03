import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Two complementary bounds for additive increments of a complex power -/

noncomputable section

open Complex Real Set
namespace AnalyticNumberTheory.AnalyticTools

private theorem dyadic_power {x u p A : ℝ} (hx : 0 < x) (hxU : x ≤ u) (hu : u ≤ 2*x)
    (hA : 0 ≤ A) (hp : p ≤ A) : u ^ p ≤ 2 ^ A * x ^ p := by
  have hv : 1 ≤ u / x := (one_le_div hx).mpr hxU
  have hv' : u / x ≤ 2 := (div_le_iff₀ hx).mpr hu
  have he : u ^ p = (u / x) ^ p * x ^ p := by rw [← Real.mul_rpow (by linarith) hx.le, div_mul_cancel₀ _ hx.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hv hp).trans
    (Real.rpow_le_rpow (by linarith) hv' hA)) (Real.rpow_nonneg hx.le _)

/-- For an additive step of length at most x, differentiating u^(s+1)
gives 4 h |s+1| x^σ whenever σ≤2. This bound retains cancellation
between adjacent powers. -/
theorem norm_cpow_increment_le_derivative {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hhx : h ≤ x)
    {s : ℂ} (hσ : s.re ≤ 2) :
    ‖((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)‖ ≤ 4 * h * ‖s + 1‖ * x ^ s.re := by
  by_cases hn : s + 1 = 0
  · simp [hn]
  have hd (u : ℝ) (hu : u ∈ Icc x (x + h)) :
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (s + 1)) ((s + 1) * (u : ℂ) ^ s) (Icc x (x + h)) u := by
    simpa using (hasDerivAt_ofReal_cpow_const (hx.trans_le hu.1).ne' hn).hasDerivWithinAt
  have hb (u : ℝ) (hu : u ∈ Icc x (x + h)) : ‖(s + 1) * (u : ℂ) ^ s‖ ≤ ‖s + 1‖ * (4 * x ^ s.re) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hx.trans_le hu.1)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    convert dyadic_power hx hu.1 (by linarith [hu.2]) (by norm_num : (0 : ℝ) ≤ 2) hσ using 1 <;> norm_num
  have h := (convex_Icc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show x ∈ Icc x (x + h) from ⟨le_rfl, by linarith⟩) (show x + h ∈ Icc x (x + h) from ⟨by linarith, le_rfl⟩)
  simp only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh] at h
  exact h.trans_eq (by ring)

/-- Bounding the two powers separately removes the factor |s+1|. Their
norm sum is at most 9 x^(σ+1), uniformly for σ≤2 and 0≤h≤x. -/
theorem norm_cpow_increment_endpoints {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hhx : h ≤ x)
    {s : ℂ} (hσ : s.re ≤ 2) :
    ‖((x + h : ℝ) : ℂ) ^ (s + 1)‖ + ‖(x : ℂ) ^ (s + 1)‖ ≤ 9 * x ^ (s.re + 1) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x + h), Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.add_re, Complex.one_re]
  have h := dyadic_power hx (u := x + h) (by linarith) (by linarith) (by norm_num : (0 : ℝ) ≤ 3)
    (by linarith : s.re + 1 ≤ 3)
  norm_num at h
  linarith

/-- First Riesz difference kernel bounds before and after the two powers
are separated. The minimum retains the more effective estimate at each height. -/
theorem norm_cpow_increment_div_riesz_le_min {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hhx : h ≤ x)
    {s : ℂ} (hσ : s.re ≤ 2) (hs₀ : s ≠ 0) (hs₁ : s + 1 ≠ 0) :
    ‖((((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / (s * (s + 1)))‖ ≤
      min (4 * h * x ^ s.re / ‖s‖) (9 * x ^ (s.re + 1) / (‖s‖ * ‖s + 1‖)) := by
  rw [norm_div, norm_mul]
  apply le_min
  · apply (div_le_div_of_nonneg_right (norm_cpow_increment_le_derivative hx hh hhx hσ) (by positivity)).trans_eq
    field_simp [norm_ne_zero_iff.mpr hs₀, norm_ne_zero_iff.mpr hs₁]
  · exact div_le_div_of_nonneg_right ((norm_sub_le ..).trans (norm_cpow_increment_endpoints hx hh hhx hσ)) (by positivity)

end AnalyticNumberTheory.AnalyticTools
