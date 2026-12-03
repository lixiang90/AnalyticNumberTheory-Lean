import AnalyticNumberTheory.PrimeDistribution.HooleyVarianceConstants
import AnalyticNumberTheory.DivisorProblems.SmoothedTotientConstants

/-! # The explicit secondary coefficient in Hooley's modulus-dependent variance -/

open Real
open AnalyticNumberTheory.DivisorProblems AnalyticNumberTheory.SieveMethods
namespace AnalyticNumberTheory.PrimeDistribution

/-- In Hooley's uniform interval formula, the coefficient multiplying Qx is
−1−C_S−log(2π). Here C_S is Euler's constant plus its convergent prime series. -/
theorem hooleyModulusVarianceConstant_eq :
    hooleyModulusVarianceConstant = -1-selbergDenominatorConstant-log (2*π) := by
  rw [hooleyModulusVarianceConstant, quadraticTotientSecondaryConstant_eq]
  ring

/-- The coefficient of Qx is strictly smaller than −1. -/
theorem hooleyModulusVarianceConstant_lt_neg_one : hooleyModulusVarianceConstant < -1 := by
  rw [hooleyModulusVarianceConstant]
  linarith [quadraticTotientSecondaryConstant_pos]

end AnalyticNumberTheory.PrimeDistribution
