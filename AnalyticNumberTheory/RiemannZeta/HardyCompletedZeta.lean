import AnalyticNumberTheory.AnalyticTools.Gamma.GaussianRatios
import Mathlib.NumberTheory.LSeries.HardyZ

/-! # Exponential normalization of completed zeta in Hardy's contour argument -/

noncomputable section

open Complex Real Set
open scoped ComplexConjugate
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.RiemannZeta

/-- Entire exponential multiplier that cancels the decay of the gamma
factor on an upward vertical line. -/
def hardyExponentialFactor (s : ℂ) : ℂ :=
  Complex.exp (-(π : ℂ) * I / 4 * (s - 1 / 2))

/-- Completed zeta multiplied by the exponential normalization. -/
def hardyCompletedZeta (s : ℂ) : ℂ :=
  hardyExponentialFactor s * completedRiemannZeta s

/-- The modulus of the multiplier depends only on the height. -/
theorem norm_hardyExponentialFactor (s : ℂ) :
    ‖hardyExponentialFactor s‖ = Real.exp (π * s.im / 4) := by
  rw [hardyExponentialFactor, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Holomorphy of the normalized completion away from the two poles. -/
theorem differentiableAt_hardyCompletedZeta {s : ℂ} (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) :
    DifferentiableAt ℂ hardyCompletedZeta s := by
  have he : Differentiable ℂ hardyExponentialFactor := by unfold hardyExponentialFactor; fun_prop
  exact (he s).mul (differentiableAt_completedZeta hs₀ hs₁)

/-- Reflection across the critical line conjugates the normalized completion. -/
theorem hardyCompletedZeta_reflection (s : ℂ) :
    hardyCompletedZeta (1 - conj s) = conj (hardyCompletedZeta s) := by
  rw [hardyCompletedZeta, hardyCompletedZeta, map_mul, completedRiemannZeta_one_sub,
    completedRiemannZeta_conj]
  congr 1
  rw [hardyExponentialFactor, hardyExponentialFactor, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]
  ring

/-- On the critical line the normalized completion is a positive real
multiple of Hardy's real Z-function. -/
theorem hardyCompletedZeta_critical (t : ℝ) :
    hardyCompletedZeta (1 / 2 + (t : ℂ) * I) =
      ((Real.exp (π * t / 4) * ‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * I)‖ * hardyZ t : ℝ) : ℂ) := by
  have he : hardyExponentialFactor (1 / 2 + (t : ℂ) * I) = (Real.exp (π * t / 4) : ℝ) := by
    rw [hardyExponentialFactor, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination -(π : ℂ) * t / 4 * Complex.I_sq
  have hG : Complex.Gammaℝ (1 / 2 + (t : ℂ) * I) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  rw [hardyCompletedZeta, he, Complex.ofReal_mul, Complex.ofReal_mul, ofReal_hardyZ]
  rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hG))]

/-- A two-sided bound on the critical line. After exponential normalization,
the residual gamma weight is comparable to (1+t)^(-1/4), uniformly down
to height zero. -/
theorem hardyCompletedZeta_critical_profile :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      c * (1 + t) ^ (-(1 / 4 : ℝ)) * ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ ≤
        ‖hardyCompletedZeta (1 / 2 + (t : ℂ) * I)‖ ∧
      ‖hardyCompletedZeta (1 / 2 + (t : ℂ) * I)‖ ≤
        C * (1 + t) ^ (-(1 / 4 : ℝ)) * ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ := by
  obtain ⟨c, C, hc, hC, H⟩ := norm_GammaReal_vertical_profile (σ := 1 / 2) (by norm_num)
  refine ⟨c, C, hc, hC, fun t ht => ?_⟩
  have h := H t
  rw [abs_of_nonneg ht] at h
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    show (1 / 2 : ℝ) / 2 - 1 / 2 = -(1 / 4 : ℝ) by norm_num] at h
  have hcancel : Real.exp (π * t / 4) * Real.exp (-(π / 4) * t) = 1 := by
    rw [← Real.exp_add, show π * t / 4 + -(π / 4) * t = 0 by ring, Real.exp_zero]
  have mul_cancel (v : ℝ) :
      Real.exp (π * t / 4) * (v * (Real.exp (-(π / 4) * t) * (1 + t) ^ (-(1 / 4 : ℝ)))) =
        v * (1 + t) ^ (-(1 / 4 : ℝ)) := by
    linear_combination (v * (1 + t) ^ (-(1 / 4 : ℝ))) * hcancel
  have h₁ := mul_le_mul_of_nonneg_left h.1 (Real.exp_pos (π * t / 4)).le
  have h₂ := mul_le_mul_of_nonneg_left h.2 (Real.exp_pos (π * t / 4)).le
  rw [mul_cancel] at h₁ h₂
  rw [hardyCompletedZeta_critical, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_hardyZ,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
  exact ⟨mul_le_mul_of_nonneg_right h₁ (norm_nonneg _), mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)⟩

end AnalyticNumberTheory.RiemannZeta
