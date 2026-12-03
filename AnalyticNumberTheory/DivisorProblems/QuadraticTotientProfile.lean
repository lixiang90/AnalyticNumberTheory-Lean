import AnalyticNumberTheory.DivisorProblems.QuadraticReciprocalTotients
import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticHarmonicProfile
import AnalyticNumberTheory.SieveMethods.SelbergDenominatorRemainder

/-! # Recovering the secondary inverse-totient terms by dilation -/

noncomputable section
open Real Finset
open AnalyticNumberTheory.AnalyticTools.Summation AnalyticNumberTheory.SieveMethods

namespace AnalyticNumberTheory.DivisorProblems

/-- The unnormalized squarefree divisor weights have the unrestricted
Selberg denominator as their summatory function. -/
theorem sum_reciprocalTotientWeight_eq_selbergDenominator (y : ℝ) :
    (∑ d ∈ Icc 1 ⌊y⌋₊, reciprocalTotientWeight d) = selbergDenominator y := by
  simp only [reciprocalTotientWeight_apply, selbergDenominator, sum_filter]

/-- The error in the centered quadratic average, multiplied by x, is precisely
the dilation sum of the harmonic profile against the unnormalized weights. -/
theorem hasSum_dilated_quadraticTotientProfile {x : ℝ} (hx : 0 < x) :
    HasSum (fun d : ℕ => reciprocalTotientWeight d * quadraticHarmonicProfile (x/d))
      (x*(quadraticReciprocalTotientSum x - reciprocalTotientMass*log x -
        (reciprocalTotientConstant - 3*reciprocalTotientMass/2))) := by
  have h := hasSum_centered_reciprocalTotient_dilates quadraticHarmonicSum (eulerMascheroniConstant-3/2)
    (fun y hy => by simp [quadraticHarmonicSum, Nat.floor_eq_zero.mpr hy]) hx
  rw [← quadraticReciprocalTotientSum_eq_convolution hx] at h
  rw [show reciprocalTotientConstant + reciprocalTotientMass*((eulerMascheroniConstant-3/2)-eulerMascheroniConstant) =
    reciprocalTotientConstant-3*reciprocalTotientMass/2 by ring] at h
  exact h

end AnalyticNumberTheory.DivisorProblems
