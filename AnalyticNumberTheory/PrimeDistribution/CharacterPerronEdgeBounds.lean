import AnalyticNumberTheory.PrimeDistribution.SharpCharacterContour
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Quantitative estimates on the three auxiliary sides of a character Perron rectangle -/

noncomputable section

open Complex Finset Set MeasureTheory
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem norm_integrand {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖characterPerronIntegrand χ x s‖ = ‖logDeriv χ.LFunction s‖ * x^s.re / ‖s‖ := by
  rw [characterPerronIntegrand,norm_div,norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos hx]

/-- Integrating the horizontal weight saves the width of the rectangle at every fixed x>1. -/
theorem integral_horizontal_rpow_le {x : ℝ} (hx : 1 < x) (a : ℝ) :
    (∫ u : ℝ in a..2, x^u) ≤ x^2/Real.log x := by
  have hl := Real.log_pos hx
  have hx₀ := zero_lt_one.trans hx
  have he : (fun u : ℝ => x^u) = (fun u : ℝ => Real.exp (u*Real.log x)) := by
    ext u; rw [Real.rpow_def_of_pos hx₀,mul_comm]
  rw [he,intervalIntegral.integral_comp_mul_right Real.exp hl.ne',integral_exp,smul_eq_mul]
  have hpow : Real.exp (2*Real.log x) = x^2 := by
    rw [two_mul,Real.exp_add,Real.exp_log hx₀,sq]
  rw [hpow,mul_comm,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hl.le

/-- The horizontal integral at a nonzero height is at most M x² / (|t| log x) when
M bounds the logarithmic derivative along the segment, independently of its width. -/
theorem norm_characterPerronHorizontal_le {x y M : ℝ} (hx : 1 < x) (hy : 0 < |y|) (hM : 0 ≤ M) (N : ℕ)
    (H : ∀ σ ∈ Icc (characterPerronLeftEdge N) 2, ‖logDeriv χ.LFunction ((σ : ℂ)+y*I)‖ ≤ M) :
    ‖characterPerronHorizontal χ x N y‖ ≤ M / |y| * (x^2/Real.log x) := by
  have hx₀ := zero_lt_one.trans hx
  have ha : characterPerronLeftEdge N ≤ 2 := by
    dsimp [characterPerronLeftEdge]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hi : IntervalIntegrable (fun u : ℝ => M / |y| * x^u) volume (characterPerronLeftEdge N) 2 :=
    (continuous_const.mul (Real.continuous_const_rpow hx₀.ne')).intervalIntegrable ..
  apply (intervalIntegral.norm_integral_le_of_norm_le ha (g:=fun u : ℝ => M / |y| * x^u) _ hi).trans
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_horizontal_rpow_le hx _) (by positivity)
  · apply Filter.Eventually.of_forall
    intro u hu
    have hden : |y| ≤ ‖(u : ℂ)+y*I‖ := by simpa using Complex.abs_im_le_norm ((u : ℂ)+y*I)
    rw [norm_integrand hx₀]
    simp only [add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
    calc _ ≤ (M*x^u)/|y| :=
           div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (H u ⟨hu.1.le,hu.2⟩)
             (Real.rpow_nonneg hx₀.le _)) hy hden
         _ = _ := by ring

/-- On the negative half-integer side the factor x^Re(s) gives exponential decay in N.
The estimate applies at every height and both character parities. -/
theorem norm_characterPerronLeftIntegral_le {x T M : ℝ} (hx : 1 ≤ x) (hT : 0 ≤ T) (hM : 0 ≤ M)
    {N : ℕ} (hN : 1 ≤ N) (H : ∀ t : ℝ, |t| ≤ T →
      ‖logDeriv χ.LFunction ((characterPerronLeftEdge N : ℂ)+t*I)‖ ≤ M) :
    ‖characterPerronLeftIntegral χ x N T‖ ≤ 2*T*M*(x^N)⁻¹ := by
  have hx₀ := zero_lt_one.trans_le hx
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : characterPerronLeftEdge N ≤ -(N : ℝ) := by dsimp [characterPerronLeftEdge]; linarith
  have hp : x^characterPerronLeftEdge N ≤ (x^N)⁻¹ := by
    simpa [Real.rpow_neg hx₀.le] using Real.rpow_le_rpow_of_exponent_le hx hs
  have H' := intervalIntegral.norm_integral_le_of_norm_le_const (a:=-T) (b:=T)
    (f:=fun t : ℝ => characterPerronIntegrand χ x ((characterPerronLeftEdge N : ℂ)+t*I)) (C:=M*(x^N)⁻¹) (by
      intro t ht
      have hmem : t ∈ Icc (-T) T := Ioc_subset_Icc_self (by simpa [uIoc_of_le (by linarith : -T ≤ T)] using ht)
      have hden : 1 ≤ ‖(characterPerronLeftEdge N : ℂ)+t*I‖ := by
        apply le_trans _ (Complex.abs_re_le_norm _)
        simp only [add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
        rw [abs_of_nonpos (by linarith : characterPerronLeftEdge N ≤ 0)]
        linarith
      rw [norm_integrand hx₀]
      apply (div_le_self (by positivity) hden).trans
      simp only [add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
      exact mul_le_mul (H t (abs_le.mpr hmem)) hp (Real.rpow_nonneg hx₀.le _) hM)
  change ‖characterPerronLeftIntegral χ x N T‖ ≤ _ at H'
  rw [abs_of_nonneg (by linarith : 0 ≤ T- -T)] at H'
  apply H'.trans_eq
  ring

end AnalyticNumberTheory.PrimeDistribution
