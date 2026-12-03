import AnalyticNumberTheory.PrimeDistribution.VariableCharacterPerronContour
import AnalyticNumberTheory.PrimeDistribution.CharacterTrivialZeroTail
import AnalyticNumberTheory.PrimeDistribution.FinitePerronWeights

/-! # Finite-height error in the primitive character explicit formula -/

noncomputable section

open Complex Finset
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- On a good horizontal line the error is bounded by the right-line Perron error,
the tail of the strictly negative trivial zeros, and the three auxiliary edges. -/
theorem norm_primitiveCharacterExplicitApproximation_sub_midpoint_le_edges
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hq : 2 ≤ q)
    {x T c : ℝ} (hx : 2 ≤ x) (hT : 0 < T) (hc : 1 < c) (N : ℕ)
    (hgood : ∀ z : ℂ, |z.im| = T → χ.LFunction z ≠ 0) :
    ‖primitiveCharacterExplicitApproximation χ x T - midpointPsiChar x χ‖ ≤
      ‖dirichletContourIntegral (fun n : ℕ => χ n * (Λ n : ℂ)) x c T - midpointPsiChar x χ‖ +
      2*(x^N)⁻¹ + (‖characterPerronHorizontalTo χ x N T c‖ +
        ‖characterPerronHorizontalTo χ x N (-T) c‖ + ‖characterPerronLeftIntegral χ x N T‖) := by
  let V := ∑ n ∈ range N, -((x : ℂ)^(-(characterTrivialZeroIndex χ n : ℂ)) /
    (-(characterTrivialZeroIndex χ n : ℂ)))
  let R := dirichletContourIntegral (fun n : ℕ => χ n * (Λ n : ℂ)) x c T
  let P := characterPerronHorizontalTo χ x N T c
  let M := characterPerronHorizontalTo χ x N (-T) c
  let W := characterPerronLeftIntegral χ x N T
  let A := (P-M+I*W)/(2*Real.pi*I)
  have hZ := sharpCharacterZeroSum_eq_contour_at_abscissa hp hq (by linarith : 0 < x) hT hc N hgood
  change sharpCharacterZeroSum χ x T =
    -characterOriginConstant χ - (1-(parityExp χ : ℂ))*(Real.log x : ℂ) + V - R + A at hZ
  have hsplit : primitiveCharacterExplicitApproximation χ x T - midpointPsiChar x χ =
      (R-midpointPsiChar x χ) + ((characterTrivialZeroTerm χ x : ℂ)-V) - A := by
    rw [primitiveCharacterExplicitApproximation, hZ]
    ring
  have hedge : ‖A‖ ≤ ‖P‖+‖M‖+‖W‖ := norm_normalized_perron_edges_le P M W
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl
    (norm_characterTrivialZeroTerm_sub_residues_le χ hx N))) hedge)

end AnalyticNumberTheory.PrimeDistribution
