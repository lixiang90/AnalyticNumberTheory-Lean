import AnalyticNumberTheory.AnalyticTools.Summation.LinearHarmonicProfile
import AnalyticNumberTheory.DivisorProblems.SmoothedReciprocalTotientConvolution
import AnalyticNumberTheory.DivisorProblems.LinearReciprocalTotients

/-! # The dilation formula for the linearly weighted reciprocal-totient mean -/

noncomputable section
open Real Finset
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.DivisorProblems

/-- Linear smoothing of the inverse totient is the divisor convolution of
the corresponding linear harmonic sum. -/
theorem linearReciprocalTotientSum_eq_convolution {x : ℝ} (hx : 0 < x) :
    linearReciprocalTotientSum x =
      ∑' d : ℕ, reciprocalTotientCoefficient d * linearHarmonicSum (x/d) :=
  sum_weighted_inv_totient_eq_dilates (fun t => 1-t) hx

/-- Dilating the centered linear harmonic profile recovers the exact
remainder after A log x+B−A in the inverse-totient mean. -/
theorem hasSum_dilated_linearTotientProfile {x : ℝ} (hx : 0 < x) :
    HasSum (fun d : ℕ => reciprocalTotientWeight d * linearHarmonicProfile (x/d))
      (x*(linearReciprocalTotientSum x - reciprocalTotientMass*log x -
        (reciprocalTotientConstant-reciprocalTotientMass))) := by
  have h := hasSum_centered_reciprocalTotient_dilates linearHarmonicSum (eulerMascheroniConstant-1)
    (fun y hy => by simp [linearHarmonicSum, Nat.floor_eq_zero.mpr hy]) hx
  rw [← linearReciprocalTotientSum_eq_convolution hx] at h
  rw [show reciprocalTotientConstant + reciprocalTotientMass*((eulerMascheroniConstant-1)-eulerMascheroniConstant) =
    reciprocalTotientConstant-reciprocalTotientMass by ring] at h
  exact h

end AnalyticNumberTheory.DivisorProblems
