import AnalyticNumberTheory.PrimeDistribution.CharacterPerronCutoff
import AnalyticNumberTheory.PrimeDistribution.CharacterTrivialZeroTail
import AnalyticNumberTheory.PrimeDistribution.SharpExplicitFormula

/-! # Explicit right-line and trivial-zero errors for the zeta contour -/

noncomputable section

open Complex Finset
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.DirichletLFunctions
open AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

/-- The ordinary midpoint Chebyshev integral has the same prime-power spacing
estimate as its twists, with the numerical constant 600. -/
theorem norm_zeta_perron_sub_midpoint_le {x T : ℝ} (hx : 2 ≤ x) (hT : 0 < T) :
    ‖dirichletContourIntegral (fun n => (Λ n : ℂ)) x (perronCutoffAbscissa x) T -
      (midpointPsi x : ℂ)‖ ≤ 600 * (x*(Real.log x)^2/T +
        Real.log x * min 1 (x/(T*primePowerCutoffDistance x))) := by
  have hχ (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 := by
    simp [Subsingleton.elim (n : ZMod 1) 1]
  simpa only [midpointPsiChar, hχ, one_mul, midpointPartialSum_vonMangoldt] using
    norm_twisted_perron_sub_midpoint_le (1 : DirichletCharacter ℂ 1) hx hT

/-- The first N negative even zeta zeros give the elementary logarithm with
remainder at most 2/x^N uniformly for x at least two. -/
theorem norm_trivialZetaZero_partial_sub_log_le {x : ℝ} (hx : 2 ≤ x) (N : ℕ) :
    ‖(∑ n ∈ range N, (x : ℂ)^(trivialZetaZero n)/trivialZetaZero n) -
      (Real.log (1-(x^2)⁻¹) : ℂ)/2‖ ≤ 2*(x^N)⁻¹ := by
  let χ := (1 : DirichletCharacter ℂ 1)
  have hχ : χ.Even := DirichletCharacter.even_one
  have hI (n : ℕ) : -(characterTrivialZeroIndex χ n : ℂ) = trivialZetaZero n := by
    simp [characterTrivialZeroIndex, parityExp_of_even hχ, trivialZetaZero]
  have hE : (characterTrivialZeroTerm χ x : ℂ) = -(Real.log (1-(x^2)⁻¹) : ℂ)/2 := by
    rw [characterTrivialZeroTerm_of_even hχ]
    push_cast
    rfl
  have H := norm_characterTrivialZeroTerm_sub_residues_le χ hx N
  simp only [hI, hE, sum_neg_distrib, sub_neg_eq_add] at H
  calc
    _ = ‖-(Real.log (1-(x^2)⁻¹) : ℂ)/2 +
          ∑ n ∈ range N, (x : ℂ)^(trivialZetaZero n)/trivialZetaZero n‖ := by congr 1; ring
    _ ≤ _ := H

end AnalyticNumberTheory.PrimeDistribution
