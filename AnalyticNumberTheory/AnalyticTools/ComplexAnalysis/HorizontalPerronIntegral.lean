import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! # Horizontal Perron integrals with a variable right endpoint -/

noncomputable section

open Complex Set MeasureTheory

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- Integrating the horizontal weight removes the width of the contour. The upper
endpoint is arbitrary and the statement remains valid for reversed limits. -/
theorem integral_horizontal_rpow_to_le {x : ℝ} (hx : 1 < x) (a b : ℝ) :
    (∫ u : ℝ in a..b, x^u) ≤ x^b / Real.log x := by
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have he : (fun u : ℝ => x^u) = (fun u : ℝ => Real.exp (u*Real.log x)) := by
    ext u
    rw [Real.rpow_def_of_pos hx₀, mul_comm]
  rw [he, intervalIntegral.integral_comp_mul_right Real.exp hl.ne', integral_exp, smul_eq_mul]
  rw [Real.rpow_def_of_pos hx₀, mul_comm (Real.log x) b, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hl.le

/-- On a horizontal segment at a nonzero height, a bound M for the numerator gives
M x^b / (|t| log x), independently of the left endpoint. -/
theorem norm_horizontal_perron_integral_le (F : ℂ → ℂ) {x t a b M : ℝ}
    (hx : 1 < x) (ht : 0 < |t|) (hab : a ≤ b) (hM : 0 ≤ M)
    (hF : ∀ σ ∈ Icc a b, ‖F ((σ : ℂ)+t*I)‖ ≤ M) :
    ‖∫ σ : ℝ in a..b, F ((σ : ℂ)+t*I) * (x : ℂ)^((σ : ℂ)+t*I) / ((σ : ℂ)+t*I)‖ ≤
      M / |t| * (x^b / Real.log x) := by
  have hx₀ := zero_lt_one.trans hx
  have hi : IntervalIntegrable (fun σ : ℝ => M / |t| * x^σ) volume a b :=
    (continuous_const.mul (Real.continuous_const_rpow hx₀.ne')).intervalIntegrable ..
  apply (intervalIntegral.norm_integral_le_of_norm_le hab (g := fun σ : ℝ => M / |t| * x^σ) _ hi).trans
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_horizontal_rpow_to_le hx a b) (by positivity)
  · apply Filter.Eventually.of_forall
    intro σ hσ
    have hden : |t| ≤ ‖(σ : ℂ)+t*I‖ := by simpa using Complex.abs_im_le_norm ((σ : ℂ)+t*I)
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx₀]
    simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    calc
      _ ≤ M*x^σ / |t| := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (hF σ ⟨hσ.1.le,hσ.2⟩) (Real.rpow_nonneg hx₀.le σ)) ht hden
      _ = _ := by ring

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
