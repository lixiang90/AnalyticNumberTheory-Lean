import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliValues
import AnalyticNumberTheory.AnalyticTools.Summation.EulerMaclaurin

/-! # Low-degree normalized periodic Bernoulli polynomials -/

noncomputable section
namespace AnalyticNumberTheory.AnalyticTools.Summation

private theorem bernoulli_eq_3 : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by decide)

/-- The cubic kernel, with the fractional part as variable. -/
theorem bernoulliKernel_three (x : ℝ) :
    bernoulliKernel 3 x = Int.fract x ^ 3 / 6 - Int.fract x ^ 2 / 4 + Int.fract x / 12 := by
  norm_num [bernoulliKernel, periodicBernoulli, bernoulliFun, Polynomial.bernoulli,
    Finset.sum_range_succ, Polynomial.map_monomial, Polynomial.eval_monomial,
    Nat.choose_eq_descFactorial_div_factorial, bernoulli_eq_3]
  ring

/-- The quartic kernel, with the fractional part as variable. -/
theorem bernoulliKernel_four (x : ℝ) :
    bernoulliKernel 4 x = Int.fract x ^ 4 / 24 - Int.fract x ^ 3 / 12 +
      Int.fract x ^ 2 / 24 - 1 / 720 := by
  norm_num [bernoulliKernel, periodicBernoulli, bernoulliFun, Polynomial.bernoulli,
    Finset.sum_range_succ, Polynomial.map_monomial, Polynomial.eval_monomial,
    Nat.choose_eq_descFactorial_div_factorial, bernoulli_eq_3, bernoulli_eq_4]
  ring

end AnalyticNumberTheory.AnalyticTools.Summation
