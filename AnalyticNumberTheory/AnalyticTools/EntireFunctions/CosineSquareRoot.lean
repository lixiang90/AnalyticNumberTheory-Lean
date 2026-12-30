import AnalyticNumberTheory.AnalyticTools.EntireFunctions.CosineOrder
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.FiniteZeroConsequences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # The entire function cos(√z) has order one half -/

noncomputable section
open Complex Metric
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- The entire function usually written as cosine of the square root. Its series
definition does not require a choice of square root. -/
def cosSquareRoot (z : ℂ) : ℂ :=
  ∑' n : ℕ, (-1)^n * z^n / ((2*n).factorial:ℂ)

/-- Substituting a square recovers the standard series of the cosine. -/
theorem hasSum_cosSquareRoot_sq (w : ℂ) :
    HasSum (fun n : ℕ => (-1)^n * (w^2)^n / ((2*n).factorial:ℂ)) (cos w) := by
  simpa only [pow_mul] using hasSum_cos w

/-- Each of the two square roots gives the same value. -/
theorem cosSquareRoot_sq (w : ℂ) : cosSquareRoot (w^2) = cos w :=
  (hasSum_cosSquareRoot_sq w).tsum_eq

/-- At every complex argument the series sums to cosine evaluated at the principal root. -/
theorem hasSum_cosSquareRoot (z : ℂ) :
    HasSum (fun n : ℕ => (-1)^n * z^n / ((2*n).factorial:ℂ)) (cos (z ^ (1/2:ℂ))) := by
  have hw : (z ^ (1/2:ℂ))^2 = z := by rw [← cpow_mul_nat]; norm_num
  simpa only [hw] using hasSum_cosSquareRoot_sq (z ^ (1/2:ℂ))

/-- The power series is normally convergent on every bounded disk, proving entireness
also across the branch cut of the principal square root. -/
theorem differentiable_cosSquareRoot : Differentiable ℂ cosSquareRoot := by
  intro z
  let R := ‖z‖+1
  let F (n : ℕ) (w : ℂ) := (-1)^n * w^n / ((2*n).factorial:ℂ)
  have hR : 0 < R := by unfold R; positivity
  have hu : Summable (fun n => ‖F n (R:ℂ)‖) := (hasSum_cosSquareRoot (R:ℂ)).summable.norm
  have hs (n) (w : ℂ) (hw : w ∈ ball (0:ℂ) R) : ‖F n w‖ ≤ ‖F n (R:ℂ)‖ := by
    rw [mem_ball,dist_zero_right] at hw
    simp only [F,norm_div,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg hR.le]
    gcongr
  have hd : DifferentiableOn ℂ cosSquareRoot (ball 0 R) :=
    Complex.differentiableOn_tsum_of_summable_norm (F := F) hu (fun n => by unfold F; fun_prop)
      isOpen_ball hs
  exact hd.differentiableAt (isOpen_ball.mem_nhds (by simp [mem_ball,R]))

/-- Descent along the squaring map yields the order bound one half. -/
theorem entireOrderLe_cosSquareRoot : EntireOrderLe cosSquareRoot (1/2) := by
  apply entireOrderLe_of_comp_pow differentiable_cosSquareRoot (show 0 < 2 by decide)
  simp_rw [cosSquareRoot_sq]
  norm_num
  exact entireFiniteType_cos.entireOrderLe

/-- The upper bound is exact since cosine has order one. -/
theorem exactOrder_cosSquareRoot : exactOrder cosSquareRoot = 1/2 := by
  have h := exactOrder_comp_pow (entireOrderLe_cosSquareRoot.hasFiniteOrder (by norm_num))
    (show 0 < 2 by decide)
  simp_rw [cosSquareRoot_sq,exactOrder_cos] at h
  norm_num at h
  linarith

/-- A nonintegral order proves infinitude of the zero set without locating its points. -/
theorem infinite_zeros_cosSquareRoot : {z | cosSquareRoot z = 0}.Infinite := by
  apply infinite_zeros_of_nonintegral_order
    (entireOrderLe_cosSquareRoot.hasFiniteOrder (by norm_num))
  intro n
  rw [exactOrder_cosSquareRoot]
  rcases Nat.eq_zero_or_pos n with hn|hn
  · rw [hn]
    norm_num
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
