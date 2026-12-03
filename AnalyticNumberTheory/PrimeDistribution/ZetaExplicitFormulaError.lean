import AnalyticNumberTheory.PrimeDistribution.FinitePerronWeights
import AnalyticNumberTheory.PrimeDistribution.VariableZetaPerronContour
import AnalyticNumberTheory.PrimeDistribution.ZetaPerronCutoffErrors

/-! # Error decomposition on a finite zeta Perron rectangle -/

noncomputable section

open Complex Finset
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

/-- At a zero-free height, the error of the truncated zeta formula is bounded by
the ordinary midpoint Perron error, the negative-even-zero tail, and the three
auxiliary edge integrals. The height, depth and right abscissa are independent. -/
theorem norm_zetaExplicitApproximation_sub_midpoint_le_edges {x T c : ℝ} (hx : 2 ≤ x)
    (hT : 0 < T) (hc : 1 < c) (R : ℝ) (hgood : ∀ z : ℂ, |z.im| = T → riemannZeta z ≠ 0) :
    ‖zetaExplicitApproximation x T - (midpointPsi x : ℂ)‖ ≤
      ‖dirichletContourIntegral (fun n => (Λ n : ℂ)) x c T - (midpointPsi x : ℂ)‖ +
      2*(x^⌈R⌉₊)⁻¹ + (‖zetaPerronHorizontalTo x R T c‖ +
        ‖zetaPerronHorizontalTo x R (-T) c‖ + ‖zetaPerronLeft x R T‖) := by
  let V := ∑ n ∈ range ⌈R⌉₊, (x : ℂ)^(trivialZetaZero n)/trivialZetaZero n
  let D := dirichletContourIntegral (fun n => (Λ n : ℂ)) x c T
  let P := zetaPerronHorizontalTo x R T c
  let M := zetaPerronHorizontalTo x R (-T) c
  let W := zetaPerronLeft x R T
  let A := (P-M+I*W)/(2*Real.pi*I)
  have hZ := sharpZetaZeroSum_eq_contour_at_abscissa (by linarith : 0 < x) hT hc R hgood
  change sharpZetaZeroSum x T = (x : ℂ) - Complex.log (2*(Real.pi : ℂ)) - V - D + A at hZ
  have hsplit : zetaExplicitApproximation x T - (midpointPsi x : ℂ) =
      (D-(midpointPsi x : ℂ)) + (V-(Real.log (1-(x^2)⁻¹) : ℂ)/2) - A := by
    rw [zetaExplicitApproximation,hZ]
    ring
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl
    (norm_trivialZetaZero_partial_sub_log_le hx ⌈R⌉₊))) (norm_normalized_perron_edges_le P M W))

end AnalyticNumberTheory.PrimeDistribution
