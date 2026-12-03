import AnalyticNumberTheory.DivisorProblems.QuadraticTotientProfile
import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticProfileIntegrals
import AnalyticNumberTheory.AnalyticTools.Summation.LogarithmicDilates

/-! # The secondary logarithm in the quadratic inverse-totient mean -/

noncomputable section
open Finset Real MeasureTheory
open AnalyticNumberTheory.SieveMethods AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DivisorProblems

/-- The coefficient of 1/x after separation of (log x)/x. It is the
unrestricted sieve constant minus the signed logarithmic moment of the kernel. -/
def quadraticTotientSecondaryConstant : ℝ := selbergDenominatorConstant -
  ∫ t in Set.Ioi 0, log t * deriv quadraticHarmonicProfile t

/-- The complete quadratic inverse-totient expansion has an absolute
O(x⁻⁵ᐟ⁴) remainder. In particular the coefficient of (log x)/x is exactly one. -/
theorem abs_quadraticReciprocalTotientSum_expansion :
    ∃ K > 0, ∀ {x : ℝ}, 0 < x →
      |quadraticReciprocalTotientSum x - reciprocalTotientMass*log x -
        (reciprocalTotientConstant - 3*reciprocalTotientMass/2) -
        (log x + quadraticTotientSecondaryConstant)/x| ≤ K*x^(-(5/4) : ℝ) := by
  obtain ⟨C, hC, HC⟩ := abs_selbergDenominator_sub_log_constant
  let D := deriv quadraticHarmonicProfile
  let J := ∫ t in Set.Ioi 0, t^(1/4 : ℝ) * |D t|
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi
    (fun t ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (abs_nonneg _))
  refine ⟨C*(1+J), by positivity, ?_⟩
  intro x hx
  have hrow (d : ℕ) : reciprocalTotientWeight d * (∫ t in Set.Ioc 0 (x/d), D t) =
      reciprocalTotientWeight d * quadraticHarmonicProfile (x/d) := by
    by_cases hd : d = 0
    · simp [hd]
    · rw [show (∫ t in Set.Ioc 0 (x/d), D t) = _ from
        integral_deriv_quadraticHarmonicProfile (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)))]
  have hs := hasSum_dilated_quadraticTotientProfile hx
  obtain ⟨hD,hL,hP⟩ := quadraticHarmonicProfile_integrable_moments
  have H := abs_smoothed_logarithmic_mean (D := D) (w := fun d => reciprocalTotientWeight d)
    reciprocalTotientWeight_nonneg (by simp) hC.le
    (fun {v} hv => by rw [sum_reciprocalTotientWeight_eq_selbergDenominator]; exact HC hv)
    hD integral_quadraticHarmonicProfile_mass hL hP hx (hs.summable.congr fun d => (hrow d).symm)
  simp_rw [hrow] at H
  rw [hs.tsum_eq] at H
  let E := quadraticReciprocalTotientSum x - reciprocalTotientMass*log x -
    (reciprocalTotientConstant - 3*reciprocalTotientMass/2) -
    (log x + quadraticTotientSecondaryConstant)/x
  have he : x*E = x*(quadraticReciprocalTotientSum x - reciprocalTotientMass*log x -
      (reciprocalTotientConstant - 3*reciprocalTotientMass/2)) -
      (log x + selbergDenominatorConstant - ∫ t in Set.Ioi 0, log t*D t) := by
    dsimp only [E, quadraticTotientSecondaryConstant, D]
    field_simp
    <;> ring
  rw [← he, abs_mul, abs_of_pos hx] at H
  change |E| ≤ _
  have hp : x^(-(5/4) : ℝ) = x^(-(1/4) : ℝ)/x := by
    rw [show (-(5/4) : ℝ)= -(1/4)-1 by norm_num, Real.rpow_sub hx, Real.rpow_one]
  rw [hp]
  have ht : |E| ≤ (C*x^(-(1/4) : ℝ))*J/x := (le_div_iff₀ hx).2 (by linarith only [H])
  exact ht.trans (by
    have hh := mul_nonneg hC.le (Real.rpow_nonneg hx.le (-(1/4) : ℝ))
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hx.le
    nlinarith only [hh])

end AnalyticNumberTheory.DivisorProblems
