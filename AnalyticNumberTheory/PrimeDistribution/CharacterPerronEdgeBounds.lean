import AnalyticNumberTheory.PrimeDistribution.SharpCharacterContour
import AnalyticNumberTheory.PrimeDistribution.FinitePerronWeights

/-! # Quantitative estimates on the three auxiliary sides of a character Perron rectangle -/

noncomputable section

open Complex Finset Set MeasureTheory
open AnalyticNumberTheory.DirichletLFunctions AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.PrimeDistribution

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Integrating the horizontal weight saves the width of the rectangle at every fixed x>1. -/
theorem integral_horizontal_rpow_le {x : ℝ} (hx : 1 < x) (a : ℝ) :
    (∫ u : ℝ in a..2, x^u) ≤ x^2/Real.log x := by
  simpa using integral_horizontal_rpow_to_le hx a 2

/-- The horizontal integral at a nonzero height is at most M x² / (|t| log x) when
M bounds the logarithmic derivative along the segment, independently of its width. -/
theorem norm_characterPerronHorizontal_le {x y M : ℝ} (hx : 1 < x) (hy : 0 < |y|) (hM : 0 ≤ M) (N : ℕ)
    (H : ∀ σ ∈ Icc (characterPerronLeftEdge N) 2, ‖logDeriv χ.LFunction ((σ : ℂ)+y*I)‖ ≤ M) :
    ‖characterPerronHorizontal χ x N y‖ ≤ M / |y| * (x^2/Real.log x) := by
  have ha : characterPerronLeftEdge N ≤ 2 := by
    dsimp [characterPerronLeftEdge]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  simpa [characterPerronHorizontal, characterPerronIntegrand] using
    norm_horizontal_perron_integral_le (fun z => -logDeriv χ.LFunction z) hx hy ha hM
      (fun u hu => by simpa only [norm_neg] using H u hu)

/-- On the negative half-integer side the factor x^Re(s) gives exponential decay in N.
The estimate applies at every height and both character parities. -/
theorem norm_characterPerronLeftIntegral_le {x T M : ℝ} (hx : 1 ≤ x) (hT : 0 ≤ T) (hM : 0 ≤ M)
    {N : ℕ} (hN : 1 ≤ N) (H : ∀ t : ℝ, |t| ≤ T →
      ‖logDeriv χ.LFunction ((characterPerronLeftEdge N : ℂ)+t*I)‖ ≤ M) :
    ‖characterPerronLeftIntegral χ x N T‖ ≤ 2*T*M*(x^N)⁻¹ := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : characterPerronLeftEdge N ≤ -(N : ℝ) := by dsimp [characterPerronLeftEdge]; linarith
  exact norm_left_perron_integral_le (fun z => -logDeriv χ.LFunction z) hx hT (by linarith) ha hM
    (fun t ht => by simpa only [norm_neg] using H t ht)

end AnalyticNumberTheory.PrimeDistribution
