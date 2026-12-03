import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Calculus.LogDeriv

/-! # The logarithmic derivative after removal of the zeta pole -/

noncomputable section

open Complex
namespace AnalyticNumberTheory.RiemannZeta

/-- Away from one and the zeros, the logarithmic derivative of the
entire factor (s−1)ζ(s) removes the polar term of ζ′/ζ. -/
theorem logDeriv_riemannZeta₁_eq {s : ℂ} (hs : s ≠ 1) (h₁ : riemannZeta₁ s ≠ 0) :
    logDeriv riemannZeta₁ s = logDeriv riemannZeta s + (s - 1)⁻¹ := by
  rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs,
    riemannZeta_eq_inv_sub_mul hs]
  field_simp [sub_ne_zero.mpr hs, h₁]
  ring

/-- The regular logarithmic derivative is holomorphic at every point
where the pole-removed zeta function is nonzero, including s=1. -/
theorem differentiableAt_logDeriv_riemannZeta₁ {s : ℂ} (hs : riemannZeta₁ s ≠ 0) :
    DifferentiableAt ℂ (logDeriv riemannZeta₁) s :=
  (differentiable_riemannZeta₁.deriv s).div (differentiable_riemannZeta₁ s) hs

/-- Its removable value at one is Euler's constant. -/
theorem logDeriv_riemannZeta₁_one : logDeriv riemannZeta₁ 1 = (Real.eulerMascheroniConstant : ℂ) := by
  simp [logDeriv_apply]

/-- At zero the regular logarithmic derivative equals log(2π)−1. -/
theorem logDeriv_riemannZeta₁_zero : logDeriv riemannZeta₁ 0 = Complex.log (2 * (Real.pi : ℂ)) - 1 := by
  have h₁ : riemannZeta₁ 0 ≠ 0 := by
    have h := riemannZeta_eq_inv_sub_mul (s := 0) (by norm_num)
    rw [riemannZeta_zero] at h
    intro hzero
    rw [hzero, mul_zero] at h
    norm_num at h
  rw [logDeriv_riemannZeta₁_eq (by norm_num) h₁, logDeriv_apply, deriv_riemannZeta_zero, riemannZeta_zero]
  norm_num
  ring

end AnalyticNumberTheory.RiemannZeta
