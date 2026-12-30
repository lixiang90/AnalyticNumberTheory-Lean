import AnalyticNumberTheory.AnalyticTools.Summation.BoundedPeriodization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integrating an integer periodization on an arbitrary period -/

noncomputable section
open MeasureTheory Set
namespace AnalyticNumberTheory.AnalyticTools.Summation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integrals of all translates on one fixed period sum to the integral
of the original function over the real line. -/
theorem hasSum_integral_translates {f : ℝ → E} (hf : Integrable f) (y : ℝ) :
    HasSum (fun n : ℤ => ∫ t in y..y+1, f (t+n)) (∫ t, f t) := by
  have he (n : ℤ) : (∫ t in y..y+1, f (t+n)) = ∫ t in y+n..y+n+1, f t := by
    rw [intervalIntegral.integral_comp_add_right, add_right_comm y (1:ℝ)]
  simp_rw [he]
  exact hf.hasSum_intervalIntegral y

/-- An integrable function can be integrated by first summing its integer
translates and then integrating over any one period. -/
theorem integral_integerPeriodization {f : ℝ → E} (hf : Integrable f) (y : ℝ) :
    (∫ t in y..y+1, integerPeriodization f t) = ∫ t, f t := by
  have h : y ≤ y+1 := by linarith
  have hs := (hasSum_integral_translates hf.norm y).summable
  have he := (hasSum_integral_translates hf y).tsum_eq
  simp_rw [intervalIntegral.integral_of_le h] at hs he
  rw [← he,intervalIntegral.integral_of_le h]
  symm
  exact integral_tsum_of_summable_integral_norm (F := fun (n : ℤ) (t : ℝ) => f (t+n))
    (fun n => ((measurePreserving_add_right volume (n:ℝ)).integrable_comp_of_integrable hf).integrableOn)
    hs

end AnalyticNumberTheory.AnalyticTools.Summation
