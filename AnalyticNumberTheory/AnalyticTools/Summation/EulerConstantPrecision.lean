import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliValues
import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicEulerTail
import AnalyticNumberTheory.AnalyticTools.Summation.LogTwoPrecision

/-! # An explicit interval for Euler's constant

Use N = 16, seven even correction terms and the sixteenth derivative
in the Euler–Maclaurin remainder. All arithmetic after the estimate for
log 2 is rational.
-/

noncomputable section
open Finset
open scoped Nat
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The normalized Bernoulli kernel at zero expressed as a rational
Bernoulli number divided by the factorial. -/
theorem bernoulliKernel_zero_arg (k : ℕ) :
    bernoulliKernel k 0 = (bernoulli k:ℝ) / k ! := by
  simpa only [Int.cast_zero] using bernoulliKernel_intCast k 0

/-- The exact rational part of the approximation with N = 16 and m = 8. -/
theorem harmonic_sixteen_sub_euler_correction :
    (harmonic 16:ℝ) - harmonicEulerCorrection 8 16 =
      43491640226352101483047/12983337293753855508480 := by
  have h : harmonic 16 = 2436559/720720 := by norm_num [harmonic,sum_range_succ]
  rw [h,harmonicEulerCorrection,show Ico 1 8 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]
  norm_num [bernoulliKernel_zero_arg,bernoulli_two,bernoulli_eq_4,bernoulli_eq_6,
    bernoulli_eq_8,bernoulli_eq_10,bernoulli_eq_12,bernoulli_eq_14]

/-- Error estimate before the approximation of log 2. The coefficient
of log 2 is four since the chosen endpoint is 16. -/
theorem abs_eulerMascheroniConstant_sub_rational_log_two_le :
    |Real.eulerMascheroniConstant -
      (43491640226352101483047/12983337293753855508480 - 4*Real.log 2)| ≤ 5/10^20 := by
  have h := abs_eulerMascheroniConstant_sub_harmonic_approx
    (by decide : 1 ≤ 16) (by decide : 1 ≤ 8)
  have hl : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
  rw [← harmonic_sixteen_sub_euler_correction,← hl,sub_right_comm]
  norm_num only [Nat.cast_ofNat] at h
  apply h.trans
  norm_num [bernoulliKernel_zero_arg,bernoulli_eq_16]

/-- A decimal approximation to Euler's constant with certified absolute
error at most 10⁻¹⁹. -/
theorem abs_eulerMascheroniConstant_sub_decimal_le :
    |Real.eulerMascheroniConstant - 0.57721566490153286062| ≤ 1/10^19 := by
  have h := abs_le.mp abs_eulerMascheroniConstant_sub_rational_log_two_le
  have hl := abs_le.mp abs_log_two_sub_decimal_le
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,hl.1,hl.2]

end AnalyticNumberTheory.AnalyticTools.Summation
