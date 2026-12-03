import Mathlib.NumberTheory.LSeries.HurwitzZetaEven

/-! # Poisson reciprocity for a shifted Gaussian on the integer lattice -/

noncomputable section
open Real Complex HurwitzZeta
namespace AnalyticNumberTheory.AnalyticTools

/-- Gaussian Poisson summation with an arbitrary real translation. Translation
becomes a phase at each integer frequency, and inversion of the scale
introduces the square root of the scale. -/
theorem shifted_gaussian_poisson (a : ℝ) {t : ℝ} (ht : 0<t) :
    (∑' n : ℤ, (Real.exp (-Real.pi*((n : ℝ)+a)^2*(1/t)) : ℂ)) =
      (Real.sqrt t : ℂ)*∑' n : ℤ, Complex.exp (2*Real.pi*I*a*n)*
        (Real.exp (-Real.pi*(n : ℝ)^2*t) : ℂ) := by
  have h := evenKernel_functional_equation (a : UnitAddCircle) (1/t)
  simp only [one_div,Real.inv_rpow ht.le,inv_inv] at h
  rw [(Complex.hasSum_ofReal.mpr (hasSum_int_evenKernel a (one_div_pos.mpr ht))).tsum_eq,
    (hasSum_int_cosKernel a ht).tsum_eq]
  simpa only [Real.sqrt_eq_rpow,one_div,Complex.ofReal_mul] using congrArg ((↑) : ℝ → ℂ) h

/-- The centered theta series is self-reciprocal after multiplication by
the square-root scale factor. -/
theorem gaussian_theta_reciprocity {t : ℝ} (ht : 0<t) :
    evenKernel 0 (1/t) = Real.sqrt t*evenKernel 0 t := by
  simpa only [Real.sqrt_eq_rpow,one_div,Real.inv_rpow ht.le,inv_inv,
    ←evenKernel_eq_cosKernel_of_zero] using evenKernel_functional_equation 0 (1/t)

end AnalyticNumberTheory.AnalyticTools
