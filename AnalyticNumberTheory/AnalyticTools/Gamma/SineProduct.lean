import AnalyticNumberTheory.AnalyticTools.EntireFunctions.SymmetricProduct
import AnalyticNumberTheory.AnalyticTools.Gamma.ReciprocalOrder
import AnalyticNumberTheory.AnalyticTools.Gamma.Hankel

/-! # Euler's sine product from paired Gamma factors -/

noncomputable section
open Complex
open AnalyticNumberTheory.AnalyticTools.EntireFunctions
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- Shifting the reciprocal Gamma product removes the zero at the origin. -/
theorem inv_gamma_add_one_eq_canonicalProduct (z : ℂ) :
    (Complex.Gamma (z+1))⁻¹ = exp ((Real.eulerMascheroniConstant:ℂ)*z) *
      canonicalProduct negativePole 1 z := by
  by_cases hz : z = 0
  · simp [hz,canonicalProduct]
  apply mul_left_cancel₀ hz
  rw [← inv_gamma_recurrence, inv_gamma_eq_canonicalProduct, mul_assoc]

/-- Reflection cancels the linear exponentials in the two canonical products. -/
theorem sin_pi_mul_eq_canonicalProduct_pair (z : ℂ) :
    sin (Real.pi*z) = Real.pi*z *
      (canonicalProduct negativePole 1 z * canonicalProduct negativePole 1 (-z)) := by
  have h := reciprocal_gamma_reflection z
  rw [inv_gamma_eq_canonicalProduct, sub_eq_neg_add, inv_gamma_add_one_eq_canonicalProduct,
    mul_neg, exp_neg, eq_div_iff (ofReal_ne_zero.mpr Real.pi_ne_zero)] at h
  rw [← h]
  field_simp

/-- Multiplication of the two absolutely convergent products gives quadratic
factors, with value one for the product itself at z = 0. -/
theorem hasProd_sine_quadratic (z : ℂ) :
    HasProd (fun n : ℕ => 1 - z^2 / ((n:ℂ)+1)^2)
      (canonicalProduct negativePole 1 z * canonicalProduct negativePole 1 (-z)) := by
  have h := hasProd_quadraticFactors (a := negativePole)
    (fun n => neg_ne_zero.mpr (Nat.cast_add_one_ne_zero n))
    ((summable_negativePole_iff _).mpr (by norm_num)) z
  simpa only [negativePole,neg_sq] using h

/-- Euler's product with zeros at the integers, in a form valid at every point. -/
theorem sin_pi_mul_eq_tprod (z : ℂ) :
    sin (Real.pi*z) = Real.pi*z * ∏' n : ℕ, (1 - z^2 / ((n:ℂ)+1)^2) := by
  rw [sin_pi_mul_eq_canonicalProduct_pair, (hasProd_sine_quadratic z).tprod_eq]

private theorem sine_factor_rescale (z : ℂ) (n : ℕ) :
    1 - (z / (Real.pi:ℂ))^2 / ((n:ℂ)+1)^2 =
      1 - z^2 / (((n:ℂ)+1)^2 * (Real.pi:ℂ)^2) := by
  rw [div_pow, div_mul_eq_div_div_swap]

/-- The quadratic product for sine converges as an unordered product, even
at its zeros. -/
theorem multipliable_sine_quadratic (z : ℂ) :
    Multipliable (fun n : ℕ => 1 - z^2 / (((n:ℂ)+1)^2 * (Real.pi:ℂ)^2)) := by
  simpa only [sine_factor_rescale] using (hasProd_sine_quadratic (z / Real.pi)).multipliable

/-- The complex sine as a product over its pairs of nonzero zeros. -/
theorem sin_eq_mul_tprod (z : ℂ) :
    sin z = z * ∏' n : ℕ, (1 - z^2 / (((n:ℂ)+1)^2 * (Real.pi:ℂ)^2)) := by
  simpa only [mul_div_cancel₀ _ (ofReal_ne_zero.mpr Real.pi_ne_zero), sine_factor_rescale]
    using sin_pi_mul_eq_tprod (z / Real.pi)

end AnalyticNumberTheory.AnalyticTools.Gamma
