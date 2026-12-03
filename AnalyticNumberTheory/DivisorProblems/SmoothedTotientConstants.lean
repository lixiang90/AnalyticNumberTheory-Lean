import AnalyticNumberTheory.DivisorProblems.LinearTotientAsymptotic
import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticProfileLogMoment
import AnalyticNumberTheory.SieveMethods.SelbergDenominatorConstant

/-! # Closed forms and signs of the secondary inverse-totient constants -/

open Real
open AnalyticNumberTheory.AnalyticTools.Summation AnalyticNumberTheory.SieveMethods
namespace AnalyticNumberTheory.DivisorProblems

/-- The quadratic secondary constant is the Selberg denominator constant
plus log(2π). -/
theorem quadraticTotientSecondaryConstant_eq :
    quadraticTotientSecondaryConstant = selbergDenominatorConstant + log (2*π) := by
  rw [quadraticTotientSecondaryConstant, integral_log_mul_deriv_quadraticHarmonicProfile, sub_neg_eq_add]

/-- The constant accompanying the half-logarithm in the linear secondary
term is (1+C_S+log(2π))/2. -/
theorem linearTotientSecondaryConstant_eq :
    linearTotientSecondaryConstant = (1+selbergDenominatorConstant+log (2*π))/2 := by
  rw [linearTotientSecondaryConstant, quadraticTotientSecondaryConstant_eq]
  ring

/-- The quadratic coefficient of 1/x is strictly positive. -/
theorem quadraticTotientSecondaryConstant_pos : 0 < quadraticTotientSecondaryConstant := by
  rw [quadraticTotientSecondaryConstant_eq]
  exact add_pos (lt_trans (by norm_num) selbergDenominatorConstant_gt) (log_pos (by linarith [Real.two_le_pi]))

/-- The linear coefficient of 1/x is strictly positive. -/
theorem linearTotientSecondaryConstant_pos : 0 < linearTotientSecondaryConstant := by
  rw [linearTotientSecondaryConstant]
  linarith [quadraticTotientSecondaryConstant_pos]

end AnalyticNumberTheory.DivisorProblems
