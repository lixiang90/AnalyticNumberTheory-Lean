import AnalyticNumberTheory.AnalyticTools.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-! # Derivatives of reciprocal gamma factors at their zeros

The residues of Gamma give the derivatives of its entire reciprocal.
The real-place factor adds the scale 1/2 and the power of pi.
-/

noncomputable section

open Complex Filter
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- The derivative of reciprocal Gamma at −n is (−1)^n n!. -/
theorem hasDerivAt_invGamma_neg_nat (n : ℕ) :
    HasDerivAt (fun s : ℂ => (Complex.Gamma s)⁻¹)
      ((-1 : ℂ)^n * (n.factorial : ℂ)) (-(n : ℂ)) := by
  have hr : (-1 : ℂ)^n / (n.factorial : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have h := (tendsto_add_nat_mul_gamma_nhdsNE n).inv₀ hr
  have hval : ((-1 : ℂ)^n / (n.factorial : ℂ))⁻¹ = (-1 : ℂ)^n * (n.factorial : ℂ) := by
    rw [inv_div, div_eq_mul_inv, ← inv_pow]
    simp [mul_comm]
  rw [← hval, hasDerivAt_iff_tendsto_slope]
  exact h.congr fun s => by simp [slope_def_module, smul_eq_mul, Complex.Gamma_neg_nat_eq_zero, mul_comm]

/-- The derivative of reciprocal Gamma-real at −2n is (−1)^n n!/(2π^n). -/
theorem hasDerivAt_invGammaReal_neg_two_mul (n : ℕ) :
    HasDerivAt (fun s : ℂ => (Complex.Gammaℝ s)⁻¹)
      (((-1 : ℂ)^n * (n.factorial : ℂ)) / (2*(Real.pi : ℂ)^n)) (-(2*(n : ℂ))) := by
  let z : ℂ := -(2*(n : ℂ))
  have hz : z/2 = -(n : ℂ) := by dsimp [z]; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr := hasDerivAt_invGamma_neg_nat n
  rw [← hz] at hr
  have hlin := (hasDerivAt_id z).div_const 2
  have h1 := hr.comp z hlin
  have h2 : Differentiable ℂ (fun s : ℂ => (Real.pi : ℂ)^(s/2)) :=
    (differentiable_id.div_const 2).const_cpow (.inl hpi)
  have he (s : ℂ) : (Complex.Gammaℝ s)⁻¹ =
      (Real.pi : ℂ)^(s/2) * (Complex.Gamma (s/2))⁻¹ := by
    rw [Complex.Gammaℝ_def, mul_inv, neg_div, Complex.cpow_neg, inv_inv]
  simp_rw [he]
  apply ((h2 z).hasDerivAt.fun_mul h1).congr_deriv
  simp only [Function.comp_apply, id_eq, hz, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero, zero_add,
    Complex.cpow_neg, Complex.cpow_natCast]
  ring

end AnalyticNumberTheory.AnalyticTools.Gamma
