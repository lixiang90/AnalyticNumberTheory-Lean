import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Recursion for the quotients of higher derivatives by a function -/

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {f : ℂ → ℂ} {z : ℂ}

/-- At a regular nonzero point the quotient of the next derivative by f
is the sum of the derivative of the current quotient and its product
with the logarithmic derivative. -/
theorem deriv_quotient_add_mul_logDeriv (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) (k : ℕ) :
    deriv (iteratedDeriv k f / f) z + iteratedDeriv k f z / f z * logDeriv f z =
      iteratedDeriv (k+1) f z / f z := by
  have ha : AnalyticAt ℂ (iteratedDeriv k f) z := by
    induction k with
    | zero => simpa using hf
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  rw [deriv_div ha.differentiableAt hf.differentiableAt hz,logDeriv_apply,iteratedDeriv_succ]
  field_simp
  ring

/-- The order-one instance relates the first two logarithmic derivatives
to the quotient of the second derivative by the original function. -/
theorem deriv_logDeriv_add_sq (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) :
    deriv (logDeriv f) z + logDeriv f z ^ 2 = iteratedDeriv 2 f z / f z := by
  simpa only [iteratedDeriv_one,logDeriv,Pi.div_apply,pow_two] using
    deriv_quotient_add_mul_logDeriv hf hz 1

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
