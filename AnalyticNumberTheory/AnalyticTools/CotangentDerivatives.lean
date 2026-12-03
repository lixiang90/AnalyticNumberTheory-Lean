import AnalyticNumberTheory.AnalyticTools.CotangentDerivativePolynomials
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Higher derivatives of cotangent away from its real poles -/

noncomputable section

open Polynomial Real Filter
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools

/-- Away from the poles, differentiating cotangent at a linear argument gives
the negative scale times one plus its square. -/
theorem hasDerivAt_cot_mul {u x : ℝ} (hx : Real.sin (u * x) ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.cot (u * y))
      (-u * (1 + Real.cot (u * x) ^ 2)) x := by
  have h := ((Real.hasDerivAt_cos (u * x)).div (Real.hasDerivAt_sin (u * x)) hx).comp
    x ((hasDerivAt_id x).const_mul u)
  simp only [Real.cot_eq_cos_div_sin]
  apply h.congr_deriv
  simp only [mul_one]
  field_simp [hx]
  ring

/-- The polynomial recurrence is the chain rule for cotangent. -/
theorem hasDerivAt_aeval_cotDerivativePolynomial (n : ℕ) {u x : ℝ}
    (hx : Real.sin (u * x) ≠ 0) :
    HasDerivAt (fun y : ℝ => aeval (Real.cot (u * y)) (cotDerivativePolynomial n))
      (-u * aeval (Real.cot (u * x)) (cotDerivativePolynomial (n + 1))) x := by
  apply (((cotDerivativePolynomial n).hasDerivAt_aeval _).comp x
    (hasDerivAt_cot_mul hx)).congr_deriv
  simp only [cotDerivativePolynomial, map_mul, map_add, map_one, map_pow, aeval_X]
  ring

/-- The nth derivative of a scaled cotangent is a polynomial in that
cotangent. The formula commutes with a continuous real-linear map, so it
also gives the real derivatives of the complex-valued cotangent. -/
theorem iteratedDeriv_cot_mul_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ →L[ℝ] E) (n : ℕ) {u x : ℝ} (hx : Real.sin (u * x) ≠ 0) :
    iteratedDeriv n (fun y : ℝ => L (Real.cot (u * y))) x =
      L ((-u) ^ n * aeval (Real.cot (u * x)) (cotDerivativePolynomial n)) := by
  induction n generalizing x with
  | zero => simp [cotDerivativePolynomial]
  | succ n ih =>
    have hc : Continuous (fun y : ℝ => Real.sin (u * y)) := by fun_prop
    have heq := (hc.continuousAt.eventually_ne hx).mono fun y hy => ih (x := y) hy
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq heq]
    have hd := (hasDerivAt_aeval_cotDerivativePolynomial n hx).const_mul ((-u) ^ n)
    have hL := L.hasFDerivAt.comp_hasDerivAt x hd
    simpa only [Function.comp_def, pow_succ, mul_assoc] using hL.deriv

/-- Scalar version of the higher cotangent derivative formula. -/
theorem iteratedDeriv_cot_mul (n : ℕ) {u x : ℝ} (hx : Real.sin (u * x) ≠ 0) :
    iteratedDeriv n (fun y : ℝ => Real.cot (u * y)) x =
      (-u) ^ n * aeval (Real.cot (u * x)) (cotDerivativePolynomial n) :=
  iteratedDeriv_cot_mul_linear (ContinuousLinearMap.id ℝ ℝ) n hx

end AnalyticNumberTheory.AnalyticTools
