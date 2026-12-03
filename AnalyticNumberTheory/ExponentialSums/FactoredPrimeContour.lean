import AnalyticNumberTheory.DirichletLFunctions.IntervalPolynomialConvolution
import AnalyticNumberTheory.ExponentialSums.PrimeContourDecomposition

/-! # Factoring the short Dirichlet convolution in the critical prime contour -/

noncomputable section
open Complex Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletLFunctions
namespace AnalyticNumberTheory.ExponentialSums

/-- The entire Type I convolution polynomial factors into the short Möbius
and von Mangoldt polynomials, for every character and complex argument. -/
theorem vaughanTypeI_polynomial_eq_product {q : ℕ} (χ : DirichletCharacter ℂ q) (U V : ℕ) (s : ℂ) :
    intervalCharacterPolynomial χ (fun n => (vaughanTypeICoeff U V n : ℂ)) 0 (U*V) s =
      intervalCharacterPolynomial χ (fun n => (μ n : ℂ)) 0 U s *
      intervalCharacterPolynomial χ (fun n => (Λ n : ℂ)) 0 V s := by
  rw [intervalCharacterPolynomial_product]
  congr 1
  funext k
  simp only [vaughanTypeICoeff,ArithmeticFunction.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hu : p.1 ≤ U <;> by_cases hv : p.2 ≤ V <;> simp [hu,hv]

/-- The critical-line numerator expressed with only two short polynomials.
The triple product can therefore use a second moment for the prime polynomial
and fourth moments for the Möbius polynomial and the L-function. -/
theorem primeContourRegularPart_eq_factored {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (U V : ℕ) (s : ℂ) :
    let M := intervalCharacterPolynomial χ (fun n => (μ n : ℂ)) 0 U s
    let P := intervalCharacterPolynomial χ (fun n => (Λ n : ℂ)) 0 V s
    primeContourRegularPart χ U V s = P+M*(-deriv χ.LFunction s)-M*P*χ.LFunction s := by
  simp only [primeContourRegularPart,vaughanTypeI_polynomial_eq_product]

end AnalyticNumberTheory.ExponentialSums
